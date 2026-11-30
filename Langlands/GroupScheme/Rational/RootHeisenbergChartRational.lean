import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelPoints
import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelLie
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Rational chart coordinates of a multipliable root group and field extension

Let `N` be a Heisenberg normal form of a multipliable root group `U` over a field `k`, with
natural vector coordinates in which the cocycle is bilinear. This module reads the chart
coordinates of rational points of `U` and the first-order chart coordinates of tangent vectors
of `U` in `k`, and proves that extending the field `k ⊆ K` applies `k → K` to both.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

section Naturality

include he he' hb

/-- Chart coordinates are natural in the test scheme. -/
theorem chartEquiv_symm_comp {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (p : VectorBilinearCoordinate.Coordinates (N.chartCoeff (e := e) (e' := e') T)) :
    (N.chartEquiv he he' hb T').symm (f ≫ N.chartEquiv he he' hb T p) =
      ⟨fun i => f.left.appTop (p.vec i), fun l => f.left.appTop (p.center l)⟩ := by
  rw [MulEquiv.symm_apply_eq, chartEquiv_apply, chartEquiv_apply, N.comp_testChartPoint he he']

theorem chartEquiv_symm_comp_vec {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (g : T ⟶ U.X) (i : Fin d) :
    ((N.chartEquiv he he' hb T').symm (f ≫ g)).vec i =
      f.left.appTop (((N.chartEquiv he he' hb T).symm g).vec i) := by
  obtain ⟨p, rfl⟩ := (N.chartEquiv he he' hb T).surjective g
  rw [chartEquiv_symm_comp he he' hb f p, MulEquiv.symm_apply_apply]

theorem chartEquiv_symm_comp_center {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (g : T ⟶ U.X) (l : Fin m) :
    ((N.chartEquiv he he' hb T').symm (f ≫ g)).center l =
      f.left.appTop (((N.chartEquiv he he' hb T).symm g).center l) := by
  obtain ⟨p, rfl⟩ := (N.chartEquiv he he' hb T).surjective g
  rw [chartEquiv_symm_comp he he' hb f p, MulEquiv.symm_apply_apply]

end Naturality

section Rational

include he he' hb

/-- The vector chart coordinates of a rational point of `U`, read in `k`. -/
def ratVec (g : rationalPoints U) : Fin d → k :=
  fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    (((N.chartEquiv he he' hb (Over.mk (𝟙 _))).symm g).vec i)

/-- The central chart coordinates of a rational point of `U`, read in `k`. -/
def ratCenter (g : rationalPoints U) : Fin m → k :=
  fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    (((N.chartEquiv he he' hb (Over.mk (𝟙 _))).symm g).center l)

/-- A rational point of `U` is determined by its chart coordinates. -/
theorem eq_of_ratVec_eq_of_ratCenter_eq {g g' : rationalPoints U}
    (hv : ratVec he he' hb g = ratVec he he' hb g')
    (hc : ratCenter he he' hb g = ratCenter he he' hb g') : g = g' := by
  apply (N.chartEquiv he he' hb (Over.mk (𝟙 _))).symm.injective
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext i
    exact (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
      (congrFun hv i)
  · funext l
    exact (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
      (congrFun hc l)

/-- Every pair of coordinate vectors is the chart coordinate pair of a rational point. -/
theorem exists_ratVec_ratCenter (x : Fin d → k) (w : Fin m → k) :
    ∃ g : rationalPoints U, ratVec he he' hb g = x ∧ ratCenter he he' hb g = w := by
  refine ⟨N.chartEquiv he he' hb (Over.mk (𝟙 _))
    ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (x i),
      fun l => (Scheme.ΓSpecIso (CommRingCat.of k)).inv (w l)⟩, ?_, ?_⟩
  · funext i
    simp only [ratVec, MulEquiv.symm_apply_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) (x i)
  · funext l
    simp only [ratCenter, MulEquiv.symm_apply_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) (w l)

omit he he' hb in
/-- The extension of a rational point, read as a point of `U` over `Spec K`, is the point
precomposed with `Spec K → Spec k`. -/
theorem baseChangePointsEquiv_rationalExtend (K : Type u) [Field K] [Algebra k K]
    (g : rationalPoints U) :
    GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (Over.mk (𝟙 _))
        (GaloisPointComparison.rationalExtend k K U g) =
      specAlgebraMapOver k K ≫ g := by
  apply Over.OverMorphism.ext
  rw [GroupScheme.baseChangePointsEquiv_left, Over.comp_left]
  exact GaloisPointComparison.rationalExtend_fst k K U g

/-- **Vector chart coordinates of extended points.** -/
theorem chartVec_rationalExtend (K : Type u) [Field K] [Algebra k K] (g : rationalPoints U) :
    chartVec he he' hb (GaloisPointComparison.rationalExtend k K U g) =
      fun i => algebraMap k K (ratVec he he' hb g i) := by
  funext i
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (((N.chartEquiv he he' hb _).symm (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U
      (Over.mk (𝟙 _)) (GaloisPointComparison.rationalExtend k K U g))).vec i) = _
  rw [baseChangePointsEquiv_rationalExtend, chartEquiv_symm_comp_vec he he' hb]
  exact ΓSpecIso_hom_algebraMap_appTop _

/-- **Central chart coordinates of extended points.** -/
theorem chartCenter_rationalExtend (K : Type u) [Field K] [Algebra k K] (g : rationalPoints U) :
    chartCenter he he' hb (GaloisPointComparison.rationalExtend k K U g) =
      fun l => algebraMap k K (ratCenter he he' hb g l) := by
  funext l
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (((N.chartEquiv he he' hb _).symm (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U
      (Over.mk (𝟙 _)) (GaloisPointComparison.rationalExtend k K U g))).center l) = _
  rw [baseChangePointsEquiv_rationalExtend, chartEquiv_symm_comp_center he he' hb]
  exact ΓSpecIso_hom_algebraMap_appTop _

section Group

variable (K : Type u) [Field K] [Algebra k K]

/-- The vector chart coordinates of rational points of `U_K` are additive. -/
theorem chartVec_mul (g h : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartVec he he' hb (g * h) = chartVec he he' hb g + chartVec he he' hb h := by
  funext l
  simp only [chartVec, map_mul, VectorBilinearCoordinate.Coordinates.vec_mul, Pi.add_apply,
    map_add]

theorem chartVec_one :
    chartVec he he' hb (1 : rationalPoints (GaloisPointComparison.baseChanged k K U)) = 0 := by
  funext l
  simp only [chartVec, map_one, VectorBilinearCoordinate.Coordinates.vec_one, Pi.zero_apply,
    map_zero]

theorem chartCenter_one :
    chartCenter he he' hb (1 : rationalPoints (GaloisPointComparison.baseChanged k K U)) = 0 := by
  funext l
  simp only [chartCenter, map_one, VectorBilinearCoordinate.Coordinates.center_one,
    Pi.zero_apply, map_zero]

theorem chartVec_inv (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartVec he he' hb g⁻¹ = -chartVec he he' hb g := by
  have h := chartVec_mul he he' hb K g⁻¹ g
  rw [inv_mul_cancel, chartVec_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

/-- On points with vanishing vector coordinates the central chart coordinates are additive. -/
theorem chartCenter_mul_of_chartVec_eq_zero
    {g : rationalPoints (GaloisPointComparison.baseChanged k K U)}
    (hg : chartVec he he' hb g = 0) (h : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartCenter he he' hb (g * h) = chartCenter he he' hb g + chartCenter he he' hb h := by
  have hv : (basePointsEquiv he he' hb (Over.mk (𝟙 _)) g).vec = 0 := by
    funext l
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
      ((congrFun hg l).trans (map_zero _).symm)
  funext l
  simp only [chartCenter, map_mul, VectorBilinearCoordinate.Coordinates.center_mul, hv,
    VectorBilinearCoordinate.form_zero_left, Pi.add_apply, map_add, Pi.zero_apply, add_zero]

/-- Every pair of coordinate vectors over `K` is the chart coordinate pair of a rational point
of `U_K`. -/
theorem exists_chartVec_chartCenter (x : Fin d → K) (w : Fin m → K) :
    ∃ g : rationalPoints (GaloisPointComparison.baseChanged k K U),
      chartVec he he' hb g = x ∧ chartCenter he he' hb g = w := by
  refine ⟨(basePointsEquiv he he' hb (Over.mk (𝟙 _))).symm
    ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of K)).inv (x i),
      fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).inv (w l)⟩, ?_, ?_⟩
  · funext i
    simp only [chartVec, MulEquiv.apply_symm_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) (x i)
  · funext l
    simp only [chartCenter, MulEquiv.apply_symm_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) (w l)

end Group

section Galois

variable (K : Type u) [Field K] [Algebra k K]

omit he he' hb in
/-- The identity of `Spec K`, from the `k`-scheme `Spec K` of `K`-coefficient points to the
pushforward of the identity test scheme over `Spec K`. -/
def specCoeffToOver :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      (Over.map (Spec.algebraMap k K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
  Over.homMk (𝟙 _) (by
    simp only [Over.map_obj_hom, Over.mk_hom]
    rfl)

omit he he' hb in
theorem baseChangeCoeffEquiv_eq_comp (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    GaloisPointComparison.baseChangeCoeffEquiv k K U g =
      specCoeffToOver K ≫
        GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (Over.mk (𝟙 _)) g := by
  apply Over.OverMorphism.ext
  rw [GaloisPointComparison.baseChangeCoeffEquiv_left, Over.comp_left,
    GroupScheme.baseChangePointsEquiv_left]
  exact (Category.id_comp _).symm

/-- Vector chart coordinates read through `K`-coefficient points. -/
theorem chartVec_eq_coeff (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartVec he he' hb g = fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      (((N.chartEquiv he he' hb ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))).symm
        (GaloisPointComparison.baseChangeCoeffEquiv k K U g)).vec l) := by
  funext l
  rw [baseChangeCoeffEquiv_eq_comp, chartEquiv_symm_comp_vec he he' hb]
  change _ = (Scheme.ΓSpecIso (CommRingCat.of K)).hom (Scheme.Hom.appTop (𝟙 _) _)
  rw [Scheme.Hom.id_appTop]
  rfl

theorem chartCenter_eq_coeff (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartCenter he he' hb g = fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      (((N.chartEquiv he he' hb ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))).symm
        (GaloisPointComparison.baseChangeCoeffEquiv k K U g)).center l) := by
  funext l
  rw [baseChangeCoeffEquiv_eq_comp, chartEquiv_symm_comp_center he he' hb]
  change _ = (Scheme.ΓSpecIso (CommRingCat.of K)).hom (Scheme.Hom.appTop (𝟙 _) _)
  rw [Scheme.Hom.id_appTop]
  rfl

/-- **Galois semilinearity of vector chart coordinates.** -/
theorem chartVec_rationalConjugate (σ : K ≃ₐ[k] K)
    (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartVec he he' hb (GaloisPointComparison.rationalConjugate k K U σ g) =
      fun l => σ (chartVec he he' hb g l) := by
  rw [chartVec_eq_coeff he he' hb K, chartVec_eq_coeff he he' hb K,
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate]
  funext l
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (((N.chartEquiv he he' hb _).symm
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫
      GaloisPointComparison.baseChangeCoeffEquiv k K U g)).vec l) = _
  rw [chartEquiv_symm_comp_vec he he' hb]
  exact congrArg (fun φ => φ.hom (((N.chartEquiv he he' hb
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))).symm
      (GaloisPointComparison.baseChangeCoeffEquiv k K U g)).vec l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (σ : K →+* K)))

/-- **Galois semilinearity of central chart coordinates.** -/
theorem chartCenter_rationalConjugate (σ : K ≃ₐ[k] K)
    (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    chartCenter he he' hb (GaloisPointComparison.rationalConjugate k K U σ g) =
      fun l => σ (chartCenter he he' hb g l) := by
  rw [chartCenter_eq_coeff he he' hb K, chartCenter_eq_coeff he he' hb K,
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate]
  funext l
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (((N.chartEquiv he he' hb _).symm
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫
      GaloisPointComparison.baseChangeCoeffEquiv k K U g)).center l) = _
  rw [chartEquiv_symm_comp_center he he' hb]
  exact congrArg (fun φ => φ.hom (((N.chartEquiv he he' hb
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))).symm
      (GaloisPointComparison.baseChangeCoeffEquiv k K U g)).center l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (σ : K →+* K)))

end Galois

end Rational

section LieCoordinates

include he he' hb

/-- Chart coordinates of affine points are natural in the coefficient algebra. -/
theorem chartVec_affineMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (w : Lie.AffinePoints U A) (i : Fin d) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom (((N.chartEquiv he he' hb
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) B)))).symm
          (Lie.affineMap U f w)).vec i) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (((N.chartEquiv he he' hb
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A)))).symm
          w).vec i)) := by
  rw [Lie.affineMap_apply, chartEquiv_symm_comp_vec he he' hb]
  exact congrArg (fun q => q.hom (((N.chartEquiv he he' hb
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A)))).symm w).vec i))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

theorem chartCenter_affineMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (w : Lie.AffinePoints U A) (l : Fin m) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom (((N.chartEquiv he he' hb
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) B)))).symm
          (Lie.affineMap U f w)).center l) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (((N.chartEquiv he he' hb
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A)))).symm
          w).center l)) := by
  rw [Lie.affineMap_apply, chartEquiv_symm_comp_center he he' hb]
  exact congrArg (fun q => q.hom (((N.chartEquiv he he' hb
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A)))).symm w).center l))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

variable [IsAffineHom U.X.hom]

/-- The first-order vector chart coordinates of a tangent vector of `U`, read in `k`. -/
def lieVec {R' : Type u} (X : GenericLie R' U) : Fin d → k :=
  fun i => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm (Additive.toMul X).val).vec i)).snd

/-- The first-order central chart coordinates of a tangent vector of `U`, read in `k`. -/
def lieCenter {R' : Type u} (X : GenericLie R' U) : Fin m → k :=
  fun l => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
    (((N.chartEquiv he he' hb (dualTest k)).symm (Additive.toMul X).val).center l)).snd

omit he he' hb in
/-- The base change of a tangent vector, read as a point of `U` over `Spec K[ε]`, is the
coefficient extension `k[ε] → K[ε]` of the tangent vector. -/
theorem baseChangePointsEquiv_baseChangeMap (K : Type u) [Field K] [Algebra k K]
    {R' S' : Type u} [CommRing R'] [Algebra R' k] [CommRing S'] [Algebra S' K]
    (X : GenericLie R' U) :
    GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U (dualTest K)
        (Additive.toMul (GenericLie.baseChangeMap R' S' K U X)).val =
      (Lie.affineBaseTestIso k K (DualNumber K)).hom ≫
        Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId k K))
          (Additive.toMul X).val := by
  have h : Lie.affineBaseChangeEquiv k K U (DualNumber K)
      (Additive.toMul (GenericLie.baseChangeMap R' S' K U X)).val =
      Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId k K))
        (Additive.toMul X).val := by
    change (Lie.kernelBaseChangeEquiv k K U K ((Lie.kernelBaseChangeEquiv k K U K).symm
      (lieKernelMap U (Algebra.ofId k K) (Additive.toMul X)))).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [← h]
  exact (Iso.hom_inv_id_assoc (Lie.affineBaseTestIso k K (DualNumber K)) _).symm

section Generic

variable (K : Type u) [Field K] [Algebra k K]

local instance chartRationalBaseChangedAffine :
    IsAffineHom (GaloisPointComparison.baseChanged k K U).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd U.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  infer_instance

/-- The first-order vector chart coordinates of a tangent vector of `U_K`, read in `K`. -/
def genericLieVec {S' : Type u} (Y : GenericLie S' (GaloisPointComparison.baseChanged k K U)) :
    Fin d → K :=
  fun i => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    ((basePointsEquiv he he' hb (dualTest K) (Additive.toMul Y).val).vec i)).snd

/-- The first-order central chart coordinates of a tangent vector of `U_K`, read in `K`. -/
def genericLieCenter {S' : Type u}
    (Y : GenericLie S' (GaloisPointComparison.baseChanged k K U)) : Fin m → K :=
  fun l => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    ((basePointsEquiv he he' hb (dualTest K) (Additive.toMul Y).val).center l)).snd

omit [IsAffineHom U.X.hom] in
/-- The coefficient extension `k[ε] → K[ε]` of a first-order point, read over `Spec K[ε]`,
has the extended first-order vector chart coordinates. -/
theorem chartVec_affineBaseTest (w : Lie.AffinePoints U (DualNumber k)) (i : Fin d) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (((N.chartEquiv he he' hb ((Over.map (Spec.algebraMap k K)).obj (dualTest K))).symm
        ((Lie.affineBaseTestIso k K (DualNumber K)).hom ≫
          Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId k K)) w)).vec
            i)).snd =
      algebraMap k K (((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
        (((N.chartEquiv he he' hb (dualTest k)).symm w).vec i)).snd) := by
  rw [Lie.affineMap_apply, ← Category.assoc, chartEquiv_symm_comp_vec he he' hb]
  simp only [Lie.affineBaseTestIso, Over.comp_left]
  exact congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (R := DualNumber k) (S := DualNumber K)
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (Algebra.ofId k K)).toRingHom))
    (((N.chartEquiv he he' hb (dualTest k)).symm w).vec i))

omit [IsAffineHom U.X.hom] in
theorem chartCenter_affineBaseTest (w : Lie.AffinePoints U (DualNumber k)) (l : Fin m) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
      (((N.chartEquiv he he' hb ((Over.map (Spec.algebraMap k K)).obj (dualTest K))).symm
        ((Lie.affineBaseTestIso k K (DualNumber K)).hom ≫
          Lie.affineMap U (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId k K)) w)).center
            l)).snd =
      algebraMap k K (((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom
        (((N.chartEquiv he he' hb (dualTest k)).symm w).center l)).snd) := by
  rw [Lie.affineMap_apply, ← Category.assoc, chartEquiv_symm_comp_center he he' hb]
  simp only [Lie.affineBaseTestIso, Over.comp_left]
  exact congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (R := DualNumber k) (S := DualNumber K)
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k)
        (Algebra.ofId k K)).toRingHom))
    (((N.chartEquiv he he' hb (dualTest k)).symm w).center l))

/-- **First-order vector chart coordinates of base-changed tangent vectors.** -/
theorem genericLieVec_baseChangeMap {R' S' : Type u} [CommRing R'] [Algebra R' k] [CommRing S']
    [Algebra S' K] (X : GenericLie R' U) :
    genericLieVec he he' hb K (GenericLie.baseChangeMap R' S' K U X) =
      fun i => algebraMap k K (lieVec he he' hb X i) := by
  funext i
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    (((N.chartEquiv he he' hb _).symm (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U
      (dualTest K) (Additive.toMul (GenericLie.baseChangeMap R' S' K U X)).val)).vec i)).snd = _
  rw [baseChangePointsEquiv_baseChangeMap]
  exact chartVec_affineBaseTest he he' hb K _ i

/-- **First-order central chart coordinates of base-changed tangent vectors.** -/
theorem genericLieCenter_baseChangeMap {R' S' : Type u} [CommRing R'] [Algebra R' k]
    [CommRing S'] [Algebra S' K] (X : GenericLie R' U) :
    genericLieCenter he he' hb K (GenericLie.baseChangeMap R' S' K U X) =
      fun l => algebraMap k K (lieCenter he he' hb X l) := by
  funext l
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    (((N.chartEquiv he he' hb _).symm (GroupScheme.baseChangePointsEquiv (Spec.algebraMap k K) U
      (dualTest K) (Additive.toMul (GenericLie.baseChangeMap R' S' K U X)).val)).center l)).snd = _
  rw [baseChangePointsEquiv_baseChangeMap]
  exact chartCenter_affineBaseTest he he' hb K _ l

end Generic

end LieCoordinates

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
