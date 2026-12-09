import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)
  (π : HilbertRepresentation.{v, w} G)

/-- The product map viewed on the subgroups carrying the Haar measures. -/
def zeroGroupMultiplication (x : P.derivedGroup.zeroGroup × centreIdentityComponent G) :
    R.zeroGroup :=
  ⟨derivedCentreMultiplication G (x.1, x.2), P.target_zeroGroup.symm ▸ Subgroup.mem_top _⟩

@[simp]
theorem coe_zeroGroupMultiplication (x : P.derivedGroup.zeroGroup × centreIdentityComponent G) :
    (P.zeroGroupMultiplication x : G) = ((x.1 : commutator G) : G) * x.2 :=
  rfl

/-- The product map on the measure domains is continuous. -/
theorem continuous_zeroGroupMultiplication : Continuous P.zeroGroupMultiplication :=
  (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {P π} {χ : centreIdentityComponent G →* ℂˣ}

/-- The action pulled back to the product factors through the restricted action and scalar. -/
theorem action_product
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (d : commutator G) (z : centreIdentityComponent G)
    (x : π.Space) :
    π.action (derivedCentreMultiplication G (d, z)) x =
      (χ z : ℂ) • (π.restrict (commutator G)).action d x := by
  rw [derivedCentreMultiplication_apply, map_mul, mul_apply_eq_comp, hχ, map_smul]
  rfl

/-- A closed invariant subspace for the derived action is invariant for the full group. -/
theorem isIrreducible_restrict (P : CompactCentreDerivedProduct R)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (hπ : π.IsIrreducible) :
    (π.restrict (commutator G)).IsIrreducible := by
  refine ⟨hπ.1, fun W hclosed hW => hπ.2 W hclosed ?_⟩
  intro g x hx
  obtain ⟨⟨d, z⟩, rfl⟩ := P.finiteCentralCover.surjective g
  rw [action_product hχ d z x]
  exact W.smul_mem _ (hW d x hx)

/-- The slice unitarity condition is unitarity on the full group in this product. -/
theorem isUnitary_of_isUnitaryOnZeroGroup (P : CompactCentreDerivedProduct R)
    (hπ : IsUnitaryOnZeroGroup R π) : π.IsUnitary :=
  fun g => hπ ⟨g, P.target_zeroGroup.symm ▸ Subgroup.mem_top g⟩

/-- In a nonzero unitary representation the central scalar has norm one. -/
theorem norm_character_eq_one (P : CompactCentreDerivedProduct R)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (hπ : IsUnitaryOnZeroGroup R π)
    (hirr : π.IsIrreducible) (z : centreIdentityComponent G) : ‖(χ z : ℂ)‖ = 1 := by
  let : Nontrivial π.Space := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have he := hπ.norm_action (⟨z, P.target_zeroGroup.symm ▸ Subgroup.mem_top _⟩ : R.zeroGroup) x
  rw [hχ z x, norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (he.trans (one_mul ‖x‖).symm)

/-- Restriction to the derived compact subgroup preserves compact finiteness. -/
theorem kFiniteVectors_restrict_eq (P : CompactCentreDerivedProduct R)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) :
    Langlands.Archimedean.kFiniteVectors (π.restrict (commutator G)).toFrechet.linearRepresentation
        P.derivedGroup.maximalCompact =
      Langlands.Archimedean.kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact := by
  ext x
  change π.Space at x
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : P.derivedGroup.maximalCompact =>
    π.action ((k : commutator G) : G) x)) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      π.action (k : G) x))
  suffices Submodule.span ℂ (Set.range fun k : P.derivedGroup.maximalCompact =>
      π.action ((k : commutator G) : G) x) =
      Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) x) by
    rw [this]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨k, rfl⟩
    have hk : ((k : commutator G) : G) ∈ R.maximalCompact := by
      change ((k : commutator G) : G) ∈ (R.maximalCompact : Set G)
      rw [← P.maximalCompact_image]
      refine ⟨((k : commutator G), 1), ⟨k.property, Set.mem_univ _⟩, ?_⟩
      simp
    exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    have hk := k.property
    change (k : G) ∈ (R.maximalCompact : Set G) at hk
    rw [← P.maximalCompact_image] at hk
    obtain ⟨⟨d, z⟩, hdz, he⟩ := hk
    change π.action (k : G) x ∈ _
    rw [← he, action_product hχ d z x]
    change (χ z : ℂ) • π.action (d : G) x ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, hdz.1⟩, rfl⟩)

section Measures

variable (P)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
  {μ : Measure R.zeroGroup} {ν : Measure P.derivedGroup.zeroGroup}
  {τ : Measure (centreIdentityComponent G)}

/-- The product-measure identity `(ν.prod τ).map P.zeroGroupMultiplication = μ` pulls
the square-integrability bound back to the product. Since `τ` is a probability measure,
the first projection pushes `ν.prod τ` forward to `ν`. -/
theorem isDiscreteSeries_restrict [IsProbabilityMeasure τ]
    (hμ : (ν.prod τ).map P.zeroGroupMultiplication = μ)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (hπ : IsDiscreteSeries R π μ)
    (hirr : π.IsIrreducible) : IsDiscreteSeries P.derivedGroup (π.restrict (commutator G)) ν := by
  let : SecondCountableTopology
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (Module.finrank ℝ 𝔸) →
      Fin (Module.finrank ℝ 𝔸) → ℂ))
  let : SecondCountableTopology G := R.isEmbedding_complexMatrixRealization.secondCountableTopology
  let : SecondCountableTopology (centreIdentityComponent G) :=
    TopologicalSpace.Subtype.secondCountableTopology (centreIdentityComponent G : Set G)
  have hunit := P.isUnitary_of_isUnitaryOnZeroGroup hπ.1
  refine ⟨fun d => hunit (d : commutator G), ?_⟩
  intro x hx y hy
  change π.Space at x y
  have hfin := P.kFiniteVectors_restrict_eq hχ
  change x ∈ _ at hx
  change y ∈ _ at hy
  have hL := hπ.2 x (hfin ▸ hx) y (hfin ▸ hy)
  rw [← hμ] at hL
  have hprod := (hL.comp_of_map P.continuous_zeroGroupMultiplication.measurable.aemeasurable).norm
  let f : P.derivedGroup.zeroGroup → ℂ := fun d =>
    ⟪x, π.action ((d : commutator G) : G) y⟫_ℂ
  have hf : Continuous f := continuous_coefficient P.derivedGroup (π.restrict (commutator G)) x y
  have heq : (fun a => ‖⟪x, π.action (P.zeroGroupMultiplication a : G) y⟫_ℂ‖) =
      (fun d => ‖f d‖) ∘ Prod.fst := by
    funext a
    rw [show (P.zeroGroupMultiplication a : G) = derivedCentreMultiplication G (a.1, a.2) from rfl,
      action_product hχ]
    change ‖⟪x, (χ a.2 : ℂ) • π.action ((a.1 : commutator G) : G) y⟫_ℂ‖ = ‖f a.1‖
    rw [inner_smul_right, norm_mul, P.norm_character_eq_one hχ hπ.1 hirr, one_mul]
  change MemLp (fun a => ‖⟪x, π.action (P.zeroGroupMultiplication a : G) y⟫_ℂ‖)
    2 (ν.prod τ) at hprod
  rw [heq] at hprod
  have hfst := measurePreserving_fst (μ := ν) (ν := τ)
  change MemLp f 2 ν
  apply (memLp_norm_iff hf.aestronglyMeasurable).mp
  rw [← hfst.map_eq]
  exact (memLp_map_measure_iff hf.norm.aestronglyMeasurable hfst.aemeasurable).mpr hprod

end Measures

/-- The Harish–Chandra spaces agree because both unitary irreducible actions are admissible
and their compact-finite vectors agree. -/
def harishChandraSpaceEquiv (P : CompactCentreDerivedProduct R)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (hπ : IsUnitaryOnZeroGroup R π)
    (hirr : π.IsIrreducible) :
    harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet ≃ₗ[ℂ]
      harishChandraSpace R π.toFrechet := by
  let σ := π.restrict (commutator G)
  have hunit := P.isUnitary_of_isUnitaryOnZeroGroup hπ
  have hunitD : σ.IsUnitary := fun d => hunit (d : G)
  have hG := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hD := P.derivedGroup.isAdmissible_of_isIrreducible_isUnitary σ
    (P.isIrreducible_restrict hχ hirr) hunitD
  apply LinearEquiv.ofEq
  rw [harishChandraSpace_eq_kFiniteVectors P.derivedGroup σ.toFrechet hD,
    harishChandraSpace_eq_kFiniteVectors R π.toFrechet hG]
  exact P.kFiniteVectors_restrict_eq hχ

@[simp]
theorem coe_harishChandraSpaceEquiv (P : CompactCentreDerivedProduct R)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) (hπ : IsUnitaryOnZeroGroup R π)
    (hirr : π.IsIrreducible)
    (x : harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet) :
    (P.harishChandraSpaceEquiv hχ hπ hirr x : π.toFrechet.Space) =
      (x : (π.restrict (commutator G)).toFrechet.Space) :=
  rfl

end Langlands.RealReductive.CompactCentreDerivedProduct
