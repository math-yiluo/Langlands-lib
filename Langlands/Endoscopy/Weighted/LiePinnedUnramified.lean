import Langlands.Endoscopy.Weighted.LiePinnedModel
import Langlands.Endoscopy.Weighted.DiagramSignResidue
import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure

/-! # A finite unramified field for the integral pinned comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedModel

open _root_.CategoryTheory _root_.AlgebraicGeometry IsLocalRing
open GroupScheme StarActionFiniteStage LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

section
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  (O : LocalField.TopologicalData F L)

private theorem integral_iff (x : L) : x ∈ O.Integers ↔ spectralNorm F L x ≤ 1 := by
  let := O.valuativeRel
  let := O.valuativeExtension
  change ValuativeRel.valuation L x ≤ 1 ↔ _
  rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vle_iff_le,
    GaloisCohomology.Local.vle_iff_spectralNorm_le (K := F), spectralNorm_one]

private theorem residue_zero (x : O.Integers) :
    x ∈ maximalIdeal O.Integers ↔ spectralNorm F L (x : L) < 1 := by
  let := O.valuativeRel
  let := O.valuativeExtension
  rw [mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (ValuativeRel.valuation L)).isUnit_iff_valuation_eq_one,
    ← GaloisCohomology.Local.valuation_lt_one_iff_spectralNorm_lt_one (K := F)]
  exact ⟨fun h => lt_of_le_of_ne x.2 h, ne_of_lt⟩

/-- The inertia subgroup calculated from the supplied local realization agrees
    with the residue kernel for the spectral valuation. -/
theorem inertia_eq : Ramification.Local.inertia O F = LocalGalois.inertia F L := by
  ext σ
  rw [← Ramification.Local.lowerRamificationGroup_zero,
    Ramification.Local.mem_lowerRamificationGroup, mem_inertia_iff]
  simp only [zero_add, pow_one]
  constructor
  · intro h x
    let y : O.Integers := ⟨x, (integral_iff O _).mpr x.property⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_lt]
    change spectralNorm F L (σ (x : L) - x) < 1
    exact (residue_zero O (Ramification.Local.integerAutomorphism O F σ y - y)).mp (h y)
  · intro h x
    let y : extensionIntegers F L := ⟨x, (integral_iff O _).mp x.property⟩
    have hy := h y
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_lt] at hy
    change spectralNorm F L (σ (x : L) - x) < 1 at hy
    exact (residue_zero O (Ramification.Local.integerAutomorphism O F σ x - x)).mpr hy

end

variable (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] [IsGalois F L]
  (O : LocalField.TopologicalData F L)

/-- Inertia at a finite Galois stage is precisely the image of separable inertia. -/
theorem mem_inertia_iff_restrict (σ : Gal(L/F)) :
    σ ∈ Ramification.Local.inertia O F ↔ ∃ τ ∈ separableInertia F, τ.restrictNormal L = σ := by
  let τ := σ.liftNormal (SeparableClosure F)
  have ht : ∀ x : L, τ (L.val x) = L.val (σ x) := by
    intro x
    change τ (algebraMap L (SeparableClosure F) x) = algebraMap L (SeparableClosure F) (σ x)
    rw [← AlgEquiv.restrictNormal_commutes τ, σ.restrict_liftNormal (SeparableClosure F)]
  rw [inertia_eq, RootCharacter.inertia_iff_lift L.val σ τ ht]
  refine exists_congr fun υ => and_congr_right fun _ => ?_
  constructor
  · intro h
    apply AlgEquiv.ext
    intro x
    exact L.val.injective ((υ.restrictNormal_commutes L x).trans (h x))
  · rintro rfl x
    exact (υ.restrictNormal_commutes L x).symm

/-- Every unramified subextension is contained in the actual inertia fixed field. -/
theorem le_fixed {E : IntermediateField F (SeparableClosure F)} (hu : E ≤ inertiaFixedField F)
    (h : E ≤ L) (x : E) :
    IntermediateField.inclusion h x ∈ IntermediateField.fixedField (Ramification.Local.inertia O F) := by
  intro σ
  obtain ⟨τ, hτ, ht⟩ := (mem_inertia_iff_restrict L O σ.val).mp σ.property
  change σ.val (IntermediateField.inclusion h x) = _
  rw [← ht]
  exact L.val.injective ((τ.restrictNormal_commutes L _).trans
    ((mem_inertiaFixedField_iff F x).mp (hu x.property) τ hτ))

private theorem split_map {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] (T : GroupScheme (Spec (CommRingCat.of R)))
    (h : IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap R B)).obj T))
    (φ : B →+* A) (hφ : ∀ x, φ (algebraMap R B x) = algebraMap R A x) :
    IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap R A)).obj T) := by
  let c := Spec.map (CommRingCat.ofHom φ)
  have hc : c ≫ Spec.algebraMap R B = Spec.algebraMap R A := by
    dsimp only [c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : R →+* A => Spec.map (CommRingCat.ofHom f)) (RingHom.ext hφ)
  exact IsSplitTorus.of_iso (groupTowerIsoOf _ c _ hc T) (h.baseChange c)

variable {K : Type} [Field K] [Algebra F K] {N : DiagramPinned F K}
  {H : LocalFieldIntegralModel F N.group} (P : LiePinnedModel N H)

private local instance spectralExt (E : Type) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F E) :=
  IntegralModel.UnramifiedTorusSplitting.spectralValuation_hasExtension F E

private local instance spectralAlg (E : Type) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] :
    Algebra ↥𝒪[F] (extensionIntegers F E) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F E)

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem splits_via {B : Type} [CommRing B] [Algebra ↥𝒪[F] B]
    (hs : IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] B)).obj P.torus.toGrp))
    (j : B →+* IntermediateField.fixedField (Ramification.Local.inertia O F))
    (hj : ∀ x, (j x : L) ∈ O.Integers)
    (hc : ∀ x : ↥𝒪[F], j (algebraMap ↥𝒪[F] B x) =
      algebraMap F (IntermediateField.fixedField (Ramification.Local.inertia O F)) x.val) :
    P.Splits O := by
  let := O.valuativeRel
  let := O.valuativeExtension
  let D := IntermediateField.fixedField (Ramification.Local.inertia O F)
  let v := (ValuativeRel.valuation L).comap (algebraMap D L)
  have : (ValuativeRel.valuation F).HasExtension v := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  let φ := j.codRestrict v.integer hj
  refine split_map P.torus.toGrp hs φ (fun x => ?_)
  apply Subtype.ext
  exact hc x

theorem splits_of_le {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E]
    (hu : E ≤ inertiaFixedField F) (h : E ≤ L)
    (hs : IsSplitTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[F] (extensionIntegers F E))).obj P.torus.toGrp)) : P.Splits O := by
  let D := IntermediateField.fixedField (Ramification.Local.inertia O F)
  let j : E →ₐ[F] D := (IntermediateField.inclusion h).codRestrict D.toSubalgebra
    (le_fixed L O hu h)
  refine P.splits_via L O hs (j.toRingHom.comp (extensionIntegers F E).subtype)
    (fun x => ?_) (fun x => j.commutes x.val)
  change IntermediateField.inclusion h x ∈ O.Integers
  rw [integral_iff, spectralNorm, minpoly.algHom_eq (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective, ← spectralNorm]
  exact x.property

/-- A single finite unramified Galois field works for every larger finite
    Galois stage, with any local-field realization of that stage. -/
theorem exists_splitting_field :
    ∃ E : IntermediateField F (SeparableClosure F), FiniteDimensional F E ∧ IsGalois F E ∧
      E ≤ inertiaFixedField F ∧ ∀ (M : IntermediateField F (SeparableClosure F))
        [FiniteDimensional F M] [IsGalois F M], E ≤ M →
          ∀ Q : LocalField.TopologicalData F M, P.Splits Q := by
  obtain ⟨E, hfin, hgal, he, _, hs⟩ :=
    IntegralModel.UnramifiedTorusSplitting.exists_finiteUnramified_isSplitTorus F P.torus P.relative
  exact ⟨E, hfin, hgal, he, fun M _ _ h Q => P.splits_of_le M Q he h hs⟩

/-- A choice of unramified splitting field, suitable for composita with
    the fields used for the other tori. -/
def splittingField : FiniteGaloisIntermediateField F (SeparableClosure F) where
  toIntermediateField := P.exists_splitting_field.choose
  finiteDimensional := P.exists_splitting_field.choose_spec.1
  isGalois := P.exists_splitting_field.choose_spec.2.1

theorem splittingField_le : P.splittingField.toIntermediateField ≤ inertiaFixedField F :=
  P.exists_splitting_field.choose_spec.2.2.1

/-- Integral coordinates at any finite Galois stage containing the chosen field. -/
def integral [Algebra L K] [IsScalarTower F L K]
    (h : P.splittingField.toIntermediateField ≤ L) : LiePinnedIntegral O N H :=
  Classical.choice (P.nonempty_integral O (P.exists_splitting_field.choose_spec.2.2.2 L h O))

end Langlands.Endoscopy.Weighted.LiePinnedModel
