import Langlands.Endoscopy.GenericIntertwining.CosetSection
import Langlands.Analysis.Local.QuotientFactorizationHaar
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.Intertwining.PQCompositionHaarReduction

/-! # Haar integrals in a complementary subgroup of a radical -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration Aubert.General.RepresentedParabolic
open scoped NNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A closed subgroup meeting each coset exactly once, recorded by elementary
conditions on the two subgroups. -/
structure ClosedComplement (H U : Subgroup G) : Prop where
  closed : IsClosed (H : Set G)
  closedU : IsClosed (U : Set G)
  disjoint : Disjoint H U
  factors : ∀ g : G, ∃ h ∈ H, ∃ u ∈ U, g = h * u

namespace ClosedComplement

variable {H U : Subgroup G} (c : ClosedComplement H U)

include c in
theorem bijective : Function.Bijective (fun u : U => leftQuotientMap H (u : G)) := by
  constructor
  · intro x y he
    have h : (y : G) * (x : G)⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    exact Subtype.ext (eq_of_mul_inv_eq_one
      (Subgroup.disjoint_def.mp c.disjoint h (U.mul_mem y.property (U.inv_mem x.property)))).symm
  · intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨x, hx, y, hy, rfl⟩ := c.factors g
      refine ⟨⟨y, hy⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      change x * y * y⁻¹ ∈ H
      rwa [mul_inv_cancel_right]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- The orbit map of the complement is open by transitivity. -/
def quotient : U ≃ₜ LeftQuotient H :=
  let : LocallyCompactSpace U := c.closedU.locallyCompactSpace
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology (U : Set G)
  let : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  let p := cosetProjection_restrict H U c.closed c.bijective.surjective
  (Equiv.ofBijective _ c.bijective).toHomeomorphOfContinuousOpen p.continuous p.isOpenMap

@[simp] theorem quotient_apply (u : U) : c.quotient u = leftQuotientMap H (u : G) := rfl

/-- Ordered multiplication is a homeomorphism with continuous inverse obtained
by reading the second coordinate in the quotient. -/
def product : H × U ≃ₜ G :=
  let t := c.quotient.symm ∘ leftQuotientMap H
  have ht (g : G) : g * (t g : G)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (c.quotient.apply_symm_apply
      (leftQuotientMap H g)))
  have hc : Continuous t :=
    c.quotient.symm.continuous.comp (leftQuotient_isOpenQuotientMap H).continuous
  { toFun := fun p => (p.1 : G) * p.2
    invFun := fun g => (⟨_, ht g⟩, t g)
    left_inv := by
      rintro ⟨h, u⟩
      have eq : t ((h : G) * u) = u := by
        apply c.quotient.injective
        rw [show t ((h : G) * u) = c.quotient.symm _ from rfl,
          Homeomorph.apply_symm_apply, quotient_apply]
        symm
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [mul_inv_cancel_right]
        exact h.property
      refine Prod.ext (Subtype.ext ?_) eq
      change (h : G) * u * (t ((h : G) * u) : G)⁻¹ = h
      rw [eq, mul_inv_cancel_right]
    right_inv := fun g => inv_mul_cancel_right g (t g : G)
    continuous_toFun := by fun_prop
    continuous_invFun := (continuous_id.mul (continuous_subtype_val.comp hc).inv).subtype_mk
      ht |>.prodMk hc }

@[simp] theorem product_apply (p : H × U) : c.product p = (p.1 : G) * p.2 := rfl

variable [T2Space G]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

private theorem subgroup_unimodular (L : Subgroup G) (hL : IsClosed (L : Set G))
    [MeasurableSpace L] [BorelSpace L] (η : Measure L) [η.IsHaarMeasure]
    (hc : ∀ C : Set G, IsCompact C → ∃ K : Subgroup G, IsCompact (K : Set G) ∧ C ⊆ K) :
    η.IsMulRightInvariant := by
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set G)
  apply isMulRightInvariant_of_forall_isCompact_subgroup
  intro C hC
  obtain ⟨K, hK, hsub⟩ := hc (Subtype.val '' C) (hC.image continuous_subtype_val)
  exact ⟨K.comap L.subtype, hL.isClosedEmbedding_subtypeVal.isCompact_preimage hK,
    fun x hx => hsub ⟨x, hx, rfl⟩⟩

include c in
/-- Haar measure on the complement induces an ambient right-invariant
quotient measure, regardless of its scale. -/
theorem right_invariant [MeasurableSpace U] [BorelSpace U] (η : Measure U) [η.IsHaarMeasure]
    (hc : ∀ C : Set G, IsCompact C → ∃ K : Subgroup G, IsCompact (K : Set G) ∧ C ⊆ K)
    (g : G) : MeasurePreserving (rightTranslate H g) (η.map c.quotient) (η.map c.quotient) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : LocallyCompactSpace H := c.closed.locallyCompactSpace
  let : LocallyCompactSpace U := c.closedU.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology (U : Set G)
  let μ := (Measure.haar : Measure G)
  let κ := (Measure.haar : Measure H)
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_forall_isCompact_subgroup μ hc
  have : κ.IsMulRightInvariant := subgroup_unimodular H c.closed κ hc
  have : η.IsMulRightInvariant := subgroup_unimodular U c.closedU η hc
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H c.closed μ κ
  have := hν.regular
  obtain ⟨a, ha⟩ := exists_smul_map_factorQuotientHomeomorph_symm H U c.product
    c.product_apply η ν hν.right_invariant
  have he : factorQuotientHomeomorph H Subtype.val c.product c.product_apply = c.quotient :=
    Homeomorph.ext fun _ => rfl
  rw [he] at ha
  have hn : ν = a • η.map c.quotient := by
    have hm := congrArg (Measure.map c.quotient) ha
    rw [Measure.map_map c.quotient.continuous.measurable c.quotient.symm.continuous.measurable,
      Homeomorph.self_comp_symm, Measure.map_id,
      Measure.map_smul a c.quotient.continuous.measurable.aemeasurable] at hm
    exact hm
  have ha0 : a ≠ 0 := fun h => hν.nonzero (by rw [hn, h, zero_smul])
  have hv : η.map c.quotient = a⁻¹ • ν := by
    rw [hn, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  rw [hv]
  exact ⟨(hν.right_invariant g).measurable, by
    rw [Measure.map_smul _ (hν.right_invariant g).measurable.aemeasurable,
      (hν.right_invariant g).map_eq]⟩

end ClosedComplement
end Langlands.Endoscopy.GenericIntertwining
