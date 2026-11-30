import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModel

/-! # The integral points of an adapted integral model of a multipliable root group

For adapted chart data `D` (module `RootHeisenbergAdaptedModel`), a rational point of `U_K`
is an integral point of the model `D.model` exactly when its chart coordinates are
`(B_V a, B_W b + q(a))` for integral vectors `a` and `b`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

section MapLemmas

variable {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] (ρ : S₁ →+* S₂) {n n' : ℕ}

/-- Ring homomorphisms commute with the linear maps `a ↦ (∑ᵢ aᵢ Mᵢₖ)ₖ`. -/
theorem map_matrixVec (M : Fin n → Fin n' → S₁) (a : Fin n → S₁) :
    (fun k => ρ (VectorBilinearCoordinate.matrixVec M a k)) =
      VectorBilinearCoordinate.matrixVec (fun i k => ρ (M i k)) (fun i => ρ (a i)) := by
  funext k
  simp [VectorBilinearCoordinate.matrixVec, map_sum, map_mul]

/-- Ring homomorphisms commute with vector-valued quadratic forms. -/
theorem map_quad (q : Fin n → Fin n → Fin n' → S₁) (a : Fin n → S₁) :
    (fun l => ρ (VectorBilinearCoordinate.quad q a l)) =
      VectorBilinearCoordinate.quad (fun i j l => ρ (q i j l)) (fun i => ρ (a i)) := by
  funext l
  simp [VectorBilinearCoordinate.quad, VectorBilinearCoordinate.form, map_sum, map_mul]

end MapLemmas

/-- The global sections of `Spec K` over itself read in `K`: the ring map of the identity test
scheme is inverse to `ΓSpecIso`. -/
theorem ΓSpecIso_hom_testRingHom_self {K : Type u} [CommRing K] (z : K) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      (testRingHom (Over.mk (𝟙 (Spec (CommRingCat.of K)))) z) = z := by
  rw [testRingHom_apply]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K)))
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv z)) = z
  rw [Scheme.Hom.id_appTop]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) z

/-- The global sections of `Spec K ⟶ Spec R` read through `ΓSpecIso`. -/
theorem ΓSpecIso_hom_algebraMap_appTop {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (z : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((Spec.algebraMap R K).appTop z) =
      algebraMap R K ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) z

/-- The morphism `Spec K → Spec R` as a morphism of test schemes over `Spec R`. -/
def specAlgebraMapOver (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    (Over.map (Spec.algebraMap R K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of R))) :=
  Over.homMk (Spec.algebraMap R K) (by simp)

/-- The base change of an integral section, read as a point over `Spec K` of the original group
scheme, is the section precomposed with `Spec K → Spec R`. -/
theorem baseChangePointsEquiv_baseChangeSectionHom {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] (H : GroupScheme (Spec (CommRingCat.of R)))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X) :
    GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) H (Over.mk (𝟙 _))
        (baseChangeSectionHom (Spec.algebraMap R K) H x) =
      specAlgebraMapOver R K ≫ x := by
  apply Over.OverMorphism.ext
  rw [GroupScheme.baseChangePointsEquiv_left, Over.comp_left]
  exact baseChangeSectionHom_fst (Spec.algebraMap R K) H x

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
    {K : Type u} [Field K] [Algebra k K]
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

section ChartCoordinates

include he he' hb

/-- The vector chart coordinates of a rational point of `U_K`, read in `K`. -/
def chartVec (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) : Fin d → K :=
  fun i => (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((basePointsEquiv he he' hb (Over.mk (𝟙 _)) g).vec i)

/-- The central chart coordinates of a rational point of `U_K`, read in `K`. -/
def chartCenter (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) : Fin m → K :=
  fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((basePointsEquiv he he' hb (Over.mk (𝟙 _)) g).center l)

/-- A rational point of `U_K` is determined by its chart coordinates. -/
theorem eq_of_chartVec_eq_of_chartCenter_eq
    {g g' : rationalPoints (GaloisPointComparison.baseChanged k K U)}
    (hv : chartVec he he' hb g = chartVec he he' hb g')
    (hc : chartCenter he he' hb g = chartCenter he he' hb g') : g = g' := by
  apply (basePointsEquiv he he' hb (Over.mk (𝟙 _))).injective
  apply VectorBilinearCoordinate.Coordinates.ext
  · funext i
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
      (congrFun hv i)
  · funext l
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
      (congrFun hc l)

end ChartCoordinates

namespace AdaptedChart

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  (D : N.AdaptedChart e e' R K)

/-- The vector coordinates of an integral section of `D.group`, read in `R`. -/
def sectionVec (x : rationalPoints D.group) : Fin d → R :=
  fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (Over.mk (𝟙 _)) x).vec i)

/-- The central coordinates of an integral section of `D.group`, read in `R`. -/
def sectionCenter (x : rationalPoints D.group) : Fin m → R :=
  fun l => (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (Over.mk (𝟙 _)) x).center l)

omit [IsDomain R] [IsFractionRing R K] in
/-- Every pair of integral vectors is the coordinate pair of an integral section. -/
theorem exists_section (a : Fin d → R) (b : Fin m → R) :
    ∃ x : rationalPoints D.group, D.sectionVec x = a ∧ D.sectionCenter x = b := by
  refine ⟨(VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c (Over.mk (𝟙 _))).symm
    ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (a i),
      fun l => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (b l)⟩, ?_, ?_⟩
  · funext i
    simp only [sectionVec, MulEquiv.apply_symm_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of R)) (a i)
  · funext l
    simp only [sectionCenter, MulEquiv.apply_symm_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of R)) (b l)

include he he' hb in
/-- The chart point of the generic image of an integral section, before reading in `K`. -/
theorem basePointsEquiv_integralPointMap (x : rationalPoints D.group) :
    basePointsEquiv he he' hb (Over.mk (𝟙 _)) ((D.model he he' hb).integralPointMap x) =
      D.quadEquiv (Over.mk (𝟙 _)) (D.coeffCongr (Over.mk (𝟙 _))
        (VectorBilinearCoordinate.pointsEquiv (CommRingCat.of R) D.c _
          (specAlgebraMapOver R K ≫ x))) := by
  have h := D.basePointsEquiv_genericIso he he' hb (Over.mk (𝟙 _))
    (baseChangeSectionHom (Spec.algebraMap R K) D.group x)
  rw [genericPointsEquiv_apply, baseChangePointsEquiv_baseChangeSectionHom] at h
  exact h

include he he' hb in
/-- **Vector chart coordinates of integral points.** -/
theorem chartVec_integralPointMap (x : rationalPoints D.group) :
    chartVec he he' hb ((D.model he he' hb).integralPointMap x) =
      VectorBilinearCoordinate.matrixVec (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j)
        (fun i => algebraMap R K (D.sectionVec x i)) := by
  have h := D.basePointsEquiv_integralPointMap he he' hb x
  funext l
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((basePointsEquiv he he' hb (Over.mk (𝟙 _)) ((D.model he he' hb).integralPointMap x)).vec l) = _
  rw [h, quadEquiv_apply, VectorBilinearCoordinate.Coordinates.vec_quadMap]
  refine (congrFun (map_matrixVec (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _) l).trans ?_
  congr 1
  · funext i' j'
    exact ΓSpecIso_hom_testRingHom_self _
  · funext i'
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((VectorBilinearCoordinate.pointsEquiv
      (CommRingCat.of R) D.c _ (specAlgebraMapOver R K ≫ x)).vec i') = _
    rw [VectorBilinearCoordinate.vec_pointsEquiv_comp]
    exact ΓSpecIso_hom_algebraMap_appTop _

include he he' hb in
/-- **Central chart coordinates of integral points.** -/
theorem chartCenter_integralPointMap (x : rationalPoints D.group) :
    chartCenter he he' hb ((D.model he he' hb).integralPointMap x) =
      VectorBilinearCoordinate.matrixVec (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j)
          (fun l => algebraMap R K (D.sectionCenter x l)) +
        VectorBilinearCoordinate.quad D.q (fun i => algebraMap R K (D.sectionVec x i)) := by
  have h := D.basePointsEquiv_integralPointMap he he' hb x
  funext l
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    ((basePointsEquiv he he' hb (Over.mk (𝟙 _))
      ((D.model he he' hb).integralPointMap x)).center l) = _
  rw [h, quadEquiv_apply, VectorBilinearCoordinate.Coordinates.center_quadMap, Pi.add_apply,
    map_add, Pi.add_apply]
  have hvec : ∀ i', (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((VectorBilinearCoordinate.pointsEquiv
      (CommRingCat.of R) D.c _ (specAlgebraMapOver R K ≫ x)).vec i') =
      algebraMap R K (D.sectionVec x i') := by
    intro i'
    rw [VectorBilinearCoordinate.vec_pointsEquiv_comp]
    exact ΓSpecIso_hom_algebraMap_appTop _
  have hcen : ∀ l', (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((VectorBilinearCoordinate.pointsEquiv
      (CommRingCat.of R) D.c _ (specAlgebraMapOver R K ≫ x)).center l') =
      algebraMap R K (D.sectionCenter x l') := by
    intro l'
    rw [VectorBilinearCoordinate.center_pointsEquiv_comp]
    exact ΓSpecIso_hom_algebraMap_appTop _
  congr 1
  · refine (congrFun (map_matrixVec (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _) l).trans ?_
    congr 1
    · funext i' j'
      exact ΓSpecIso_hom_testRingHom_self _
    · funext l'
      exact hcen l'
  · refine (congrFun (map_quad (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom _ _) l).trans ?_
    congr 1
    · funext i' j' l'
      exact ΓSpecIso_hom_testRingHom_self _
    · funext i'
      exact hvec i'

include he he' hb in
/-- **The integral points of the adapted model in chart coordinates.** A rational point of `U_K`
is an integral point of `D.model` exactly when its chart coordinates are `(B_V a, B_W b + q(a))`
for integral vectors `a` and `b`. -/
theorem mem_integralPoints_iff (g : rationalPoints (GaloisPointComparison.baseChanged k K U)) :
    g ∈ (D.model he he' hb).integralPoints ↔
      ∃ (a : Fin d → R) (b : Fin m → R),
        chartVec he he' hb g = VectorBilinearCoordinate.matrixVec
            (fun i j => (D.BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap R K (a i)) ∧
          chartCenter he he' hb g = VectorBilinearCoordinate.matrixVec
              (fun i j => (D.BW : Matrix (Fin m) (Fin m) K) i j) (fun l => algebraMap R K (b l)) +
            VectorBilinearCoordinate.quad D.q (fun i => algebraMap R K (a i)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨D.sectionVec x, D.sectionCenter x, D.chartVec_integralPointMap he he' hb x,
      D.chartCenter_integralPointMap he he' hb x⟩
  · rintro ⟨a, b, hv, hc⟩
    obtain ⟨x, hxa, hxb⟩ := D.exists_section a b
    refine ⟨x, eq_of_chartVec_eq_of_chartCenter_eq he he' hb ?_ ?_⟩
    · rw [D.chartVec_integralPointMap he he' hb x, hv, hxa]
    · rw [D.chartCenter_integralPointMap he he' hb x, hc, hxa, hxb]

end AdaptedChart

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
