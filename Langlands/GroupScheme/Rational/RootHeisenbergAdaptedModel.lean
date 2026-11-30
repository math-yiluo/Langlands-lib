import Langlands.GroupScheme.Rational.RootHeisenbergChartGroup
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Torus.Split
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.GaloisPointRational

/-! # Integral models of a multipliable root group from adapted chart coordinates

Let `N` be a Heisenberg normal form of a multipliable root group `U` over a field `k`, with
natural vector coordinates in which its cocycle is bilinear, and let `R` be a domain with
fraction field `K ⊇ k`. Invertible matrices `B_V`, `B_W` over `K`, a quadratic form `q` and
coefficients `c` in `R` related by `IsQuadCompatible` define an integral model of `U_K`: the
vector bilinear coordinate group over `R` with cocycle `c`, whose points `(a, b)` correspond to
the chart points `incl(B_W b + q(a)) · sec(B_V a)`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

/-- The ring map `K → Γ(T, 𝒪)` of a test scheme `T` over `Spec K`. -/
def testRingHom {K : Type u} [CommRing K] (T : Over (Spec (CommRingCat.of K))) :
    K →+* Γ(T.left, ⊤) :=
  T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem testRingHom_apply {K : Type u} [CommRing K] (T : Over (Spec (CommRingCat.of K)))
    (x : K) : testRingHom T x = T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv x) := rfl

/-- The ring map of a test scheme over `Spec K`, viewed over `Spec A` through `A → K`, is the
ring map of `T` composed with `A → K`. -/
theorem testRingHom_map {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (T : Over (Spec (CommRingCat.of K))) (r : A) :
    testRingHom ((Over.map (Spec.algebraMap A K)).obj T) r = testRingHom T (algebraMap A K r) := by
  change (T.hom ≫ Spec.algebraMap A K).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) =
    T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap A K r))
  rw [Scheme.Hom.comp_appTop]
  exact congrArg T.hom.appTop
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap A K))) r).symm

/-- The ring maps of test schemes are compatible with morphisms of test schemes. -/
theorem testRingHom_comp {K : Type u} [CommRing K] {T T' : Over (Spec (CommRingCat.of K))}
    (f : T' ⟶ T) (x : K) : f.left.appTop (testRingHom T x) = testRingHom T' x := by
  change f.left.appTop (T.hom.appTop _) = T'.hom.appTop _
  rw [← Over.w f, Scheme.Hom.comp_appTop]
  rfl

theorem algebraMap_algΓ {A : Type u} [CommRing A] (T : Over (Spec (CommRingCat.of A))) (r : A) :
    algebraMap (CommRingCat.of A) ((algΓ (CommRingCat.of A)).obj T).unop r = testRingHom T r :=
  rfl

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} (N : HeisenbergNormalForm C) {d m : ℕ}
    (e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤)))
    (e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤)))
    (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k K]

/-- **Adapted chart data** over `R`: invertible matrices `B_V`, `B_W` over `K`, a quadratic
form `q` over `K` and cocycle coefficients `c` in `R`, such that `(a, b) ↦ (B_V a, B_W b + q(a))`
carries the cocycle `c` to the chart cocycle of `N`. -/
structure AdaptedChart where
  /-- The matrix of the vector coordinate. -/
  BV : (Matrix (Fin d) (Fin d) K)ˣ
  /-- The matrix of the central coordinate. -/
  BW : (Matrix (Fin m) (Fin m) K)ˣ
  /-- The quadratic correction of the central coordinate. -/
  q : Fin d → Fin d → Fin m → K
  /-- The integral cocycle coefficients. -/
  c : Fin d → Fin d → Fin m → R
  compat : VectorBilinearCoordinate.IsQuadCompatible (fun i j l => algebraMap R K (c i j l))
    (fun i j l => algebraMap k K (N.chartCoefficients e e' i j l))
    (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j) (fun i j => (BW : Matrix (Fin m) (Fin m) K) i j) q


section MatrixInverse

variable {S' : Type u} [CommRing S'] {n : ℕ}

theorem matrixVec_eq_vecMul (M : Fin n → Fin n → S') (a : Fin n → S') :
    VectorBilinearCoordinate.matrixVec M a = Matrix.vecMul a (Matrix.of M) := by
  funext l
  simp [VectorBilinearCoordinate.matrixVec, Matrix.vecMul, dotProduct]

theorem matrixVec_map_inv_matrixVec_map (φ : K →+* S') (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (a : Fin n → S') :
    VectorBilinearCoordinate.matrixVec (fun i j => φ ((B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) i j))
      (VectorBilinearCoordinate.matrixVec (fun i j => φ ((B : Matrix (Fin n) (Fin n) K) i j)) a) =
      a := by
  rw [matrixVec_eq_vecMul, matrixVec_eq_vecMul, Matrix.vecMul_vecMul]
  have : Matrix.of (fun i j => φ ((B : Matrix (Fin n) (Fin n) K) i j)) *
      Matrix.of (fun i j => φ ((B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) i j)) = 1 := by
    change (B : Matrix (Fin n) (Fin n) K).map φ * ((B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K).map φ = 1
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one (⇑φ) φ.map_zero φ.map_one]
  rw [this, Matrix.vecMul_one]

theorem matrixVec_map_matrixVec_map_inv (φ : K →+* S') (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (a : Fin n → S') :
    VectorBilinearCoordinate.matrixVec (fun i j => φ ((B : Matrix (Fin n) (Fin n) K) i j))
      (VectorBilinearCoordinate.matrixVec
        (fun i j => φ ((B⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) i j)) a) = a := by
  simpa only [inv_inv] using matrixVec_map_inv_matrixVec_map K φ B⁻¹ a

end MatrixInverse

namespace AdaptedChart

variable {N e e' R K} (D : N.AdaptedChart e e' R K)

omit [IsDomain R] [IsFractionRing R K] in
theorem compat_testRingHom (T : Over (Spec (CommRingCat.of K))) :
    VectorBilinearCoordinate.IsQuadCompatible
      (fun i j l => testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l))
      (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T))
      (fun i j => testRingHom T ((D.BV : Matrix (Fin d) (Fin d) K) i j))
      (fun i j => testRingHom T ((D.BW : Matrix (Fin m) (Fin m) K) i j))
      (fun i j l => testRingHom T (D.q i j l)) := by
  have hc : ∀ i j l, testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l) =
      testRingHom T (algebraMap R K (D.c i j l)) := fun _ _ _ => testRingHom_map T _
  have hd : ∀ i j l, N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T) i j l =
      testRingHom T (algebraMap k K (N.chartCoefficients e e' i j l)) := by
    intro i j l
    change testRingHom ((Over.map (Spec.algebraMap k K)).obj T) (N.chartCoefficients e e' i j l) = _
    exact testRingHom_map (A := k) T _
  intro i j l
  simp only [hc, hd]
  exact D.compat.map (testRingHom T) i j l

/-- The quadratic coordinate change over the global sections of a test scheme over `Spec K`,
as a multiplicative equivalence. -/
def quadEquiv (T : Over (Spec (CommRingCat.of K))) :
    VectorBilinearCoordinate.Coordinates
        (fun i j l => testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l)) ≃*
      VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)) :=
  MulEquiv.ofBijective (VectorBilinearCoordinate.Coordinates.quadMap _ _ _ (D.compat_testRingHom T))
    (VectorBilinearCoordinate.Coordinates.quadMap_bijective _
      (matrixVec_map_inv_matrixVec_map K (testRingHom T) D.BV)
      (matrixVec_map_matrixVec_map_inv K (testRingHom T) D.BV)
      (matrixVec_map_inv_matrixVec_map K (testRingHom T) D.BW)
      (matrixVec_map_matrixVec_map_inv K (testRingHom T) D.BW))

omit [IsDomain R] [IsFractionRing R K] in
theorem quadEquiv_apply (T : Over (Spec (CommRingCat.of K)))
    (x : VectorBilinearCoordinate.Coordinates
        (fun i j l => testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l))) :
    D.quadEquiv T x = VectorBilinearCoordinate.Coordinates.quadMap _ _ _
      (D.compat_testRingHom T) x := rfl

end AdaptedChart

section Model

variable {N e e' R K}
variable (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
  (hb : IsBilinearVectorPairing e e' N.cocycle)

include he he' hb in
/-- The points of `U_K` over a test scheme over `Spec K`, as vector bilinear coordinates with the
chart coefficients: chart points over the test scheme viewed over `Spec k`. -/
def basePointsEquiv (T : Over (Spec (CommRingCat.of K))) :
    (T ⟶ (GaloisPointComparison.baseChanged k K U).X) ≃*
      VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)) :=
  (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U T).trans
    (N.chartEquiv he he' hb _).symm

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

/-- The vector bilinear coordinate group scheme over `R` of adapted chart data. -/
abbrev group : GroupScheme (Spec (CommRingCat.of R)) :=
  VectorBilinearCoordinate.groupScheme (CommRingCat.of R) D.c

/-- The coordinates of points of `D.group` over a test scheme, with the coefficients read in the
global sections of the test scheme. -/
def coeffCongr (T : Over (Spec (CommRingCat.of K))) :
    VectorBilinearCoordinate.Coordinates (VectorBilinearCoordinate.algebraCoefficients
        (CommRingCat.of R) D.c
        ((algΓ (CommRingCat.of R)).obj ((Over.map (Spec.algebraMap R K)).obj T)).unop) ≃*
      VectorBilinearCoordinate.Coordinates
        (fun i j l => testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l)) where
  toFun p := ⟨p.vec, p.center⟩
  invFun p := ⟨p.vec, p.center⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The points of the generic fibre of `D.group` over a test scheme over `Spec K`, carried to
chart coordinates by the quadratic coordinate change. -/
def genericPointsEquiv (T : Over (Spec (CommRingCat.of K))) :
    (T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) ≃*
      VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)) :=
  (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group T).trans
    ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c
      ((Over.map (Spec.algebraMap R K)).obj T)).trans ((D.coeffCongr T).trans (D.quadEquiv T)))

end AdaptedChart

end Model

section Naturality

variable {N e e' R K}

theorem chartCoeff_map_eq (T : Over (Spec (CommRingCat.of K))) (i j : Fin d) (l : Fin m) :
    N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T) i j l =
      testRingHom T (algebraMap k K (N.chartCoefficients e e' i j l)) := by
  change testRingHom ((Over.map (Spec.algebraMap k K)).obj T) (N.chartCoefficients e e' i j l) = _
  exact testRingHom_map (A := k) T _

/-- Restriction of chart coordinates along a morphism of test schemes over `Spec K`. -/
def chartRes {T T' : Over (Spec (CommRingCat.of K))} (f : T' ⟶ T) :
    VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)) →*
      VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T')) :=
  VectorBilinearCoordinate.Coordinates.map f.left.appTop.hom (fun i j l => by
    change f.left.appTop _ = _
    rw [chartCoeff_map_eq, chartCoeff_map_eq, testRingHom_comp])

variable (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
  (hb : IsBilinearVectorPairing e e' N.cocycle)

include he he' hb in
theorem chartEquiv_chartRes {T T' : Over (Spec (CommRingCat.of K))} (f : T' ⟶ T)
    (p : VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T))) :
    N.chartEquiv he he' hb _ (chartRes f p) =
      (Over.map (Spec.algebraMap k K)).map f ≫ N.chartEquiv he he' hb _ p := by
  rw [chartEquiv_apply, chartEquiv_apply, N.comp_testChartPoint he he']
  rfl

include he he' hb in
theorem basePointsEquiv_naturality {T T' : Over (Spec (CommRingCat.of K))} (f : T' ⟶ T)
    (x : T ⟶ (GaloisPointComparison.baseChanged k K U).X) :
    basePointsEquiv he he' hb T' (f ≫ x) = chartRes f (basePointsEquiv he he' hb T x) := by
  apply (N.chartEquiv he he' hb _).injective
  rw [chartEquiv_chartRes he he' hb]
  simp only [basePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact GroupScheme.baseChangePointsEquiv_naturality _ U f x

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

omit [IsDomain R] [IsFractionRing R K] in
theorem genericPointsEquiv_apply (T : Over (Spec (CommRingCat.of K)))
    (x : T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) :
    D.genericPointsEquiv T x = D.quadEquiv T (D.coeffCongr T (VectorBilinearCoordinate.pointsEquiv
      (CommRingCat.of R) D.c _ (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group T x))) :=
  rfl

omit [IsDomain R] [IsFractionRing R K] in
theorem genericPointsEquiv_naturality {T T' : Over (Spec (CommRingCat.of K))} (f : T' ⟶ T)
    (x : T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) :
    D.genericPointsEquiv T' (f ≫ x) = chartRes f (D.genericPointsEquiv T x) := by
  have h12 : VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
      (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group T' (f ≫ x)) =
      (VectorBilinearCoordinate.functor (CommRingCat.of R) D.c).map
        ((algΓ (CommRingCat.of R)).map ((Over.map (Spec.algebraMap R K)).map f)).unop
        (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
          (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group T x)) := by
    rw [GroupScheme.baseChangePointsEquiv_naturality,
      VectorBilinearCoordinate.pointsEquiv_naturality]
  rw [genericPointsEquiv_apply, genericPointsEquiv_apply]
  rw [h12]
  generalize VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
    (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) D.group T x) = p
  have hp : D.coeffCongr T' ((VectorBilinearCoordinate.functor (CommRingCat.of R) D.c).map
      ((algΓ (CommRingCat.of R)).map ((Over.map (Spec.algebraMap R K)).map f)).unop p) =
      VectorBilinearCoordinate.Coordinates.map f.left.appTop.hom
        (fun i j l => testRingHom_comp ((Over.map (Spec.algebraMap R K)).map f) _)
        (D.coeffCongr T p) := rfl
  rw [hp, quadEquiv_apply, quadEquiv_apply]
  have hcT : ∀ i j l, f.left.appTop.hom
      (testRingHom ((Over.map (Spec.algebraMap R K)).obj T) (D.c i j l)) =
      testRingHom ((Over.map (Spec.algebraMap R K)).obj T') (D.c i j l) :=
    fun i j l => testRingHom_comp ((Over.map (Spec.algebraMap R K)).map f) _
  refine (VectorBilinearCoordinate.Coordinates.quadMap_map f.left.appTop.hom
    (D.compat_testRingHom T) (D.compat_testRingHom T') hcT
    (fun i j l => by
      change f.left.appTop _ = _
      rw [chartCoeff_map_eq, chartCoeff_map_eq, testRingHom_comp])
    (fun i j => testRingHom_comp f _) (fun i j => testRingHom_comp f _)
    (fun i j l => testRingHom_comp f _) (D.coeffCongr T p)).symm

end AdaptedChart

end Naturality

section IntegralModel

variable {N e e' R K}
variable (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
  (hb : IsBilinearVectorPairing e e' N.cocycle)

namespace AdaptedChart

variable (D : N.AdaptedChart e e' R K)

include he he' hb in
/-- **The integral model of adapted chart data.** The vector bilinear coordinate group over `R`
with cocycle `c`; on points over every test scheme over `Spec K`, its generic fibre is identified
with `U_K` by `(a, b) ↦ incl(B_W b + q(a)) · sec(B_V a)`. -/
def model : IntegralModel R K (GaloisPointComparison.baseChanged k K U) where
  group := D.group
  affine := VectorBilinearCoordinate.isAffineHom _ _
  flat := VectorBilinearCoordinate.flat _ _
  finiteType := VectorBilinearCoordinate.locallyOfFiniteType _ _
  genericIso :=
    isoOfPointModels
      (fun T : Over (Spec (CommRingCat.of K)) => VectorBilinearCoordinate.Coordinates
        (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)))
      (fun f => chartRes f) D.genericPointsEquiv (basePointsEquiv he he' hb)
      (fun f x => D.genericPointsEquiv_naturality f x)
      (fun f y => basePointsEquiv_naturality he he' hb f y)

theorem model_group : (D.model he he' hb).group = D.group := rfl

/-- The model is smooth. -/
theorem model_isSmooth : (D.model he he' hb).IsSmooth :=
  VectorBilinearCoordinate.smooth _ _

/-- On points over every test scheme over `Spec K`, the generic identification of the model is
the chart identification. -/
theorem basePointsEquiv_genericIso (T : Over (Spec (CommRingCat.of K)))
    (x : T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R K)).obj D.group).X) :
    basePointsEquiv he he' hb T (x ≫ (D.model he he' hb).genericIso.hom.hom.hom) =
      D.genericPointsEquiv T x :=
  isoOfPointModels_hom
    (fun T : Over (Spec (CommRingCat.of K)) => VectorBilinearCoordinate.Coordinates
      (N.chartCoeff (e := e) (e' := e') ((Over.map (Spec.algebraMap k K)).obj T)))
    (fun f => chartRes f) D.genericPointsEquiv (basePointsEquiv he he' hb)
    (fun f x => D.genericPointsEquiv_naturality f x)
    (fun f y => basePointsEquiv_naturality he he' hb f y) T x

end AdaptedChart

end IntegralModel

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
