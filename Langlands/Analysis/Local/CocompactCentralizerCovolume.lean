import Langlands.Global.AdelicParabolicCompactCover
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Analysis.Local.QuotientMeasure

/-! # Centralizers in a cocompact discrete subgroup

For a discrete subgroup `Γ` of a locally compact Hausdorff group `H` with compact quotient
`Γ \ H` and an element `γ₀` of `Γ` with centralizer `C`, the quotient `(Γ ∩ C) \ C` is compact.
Consequently every quotient measure on it that is compatible with a measure on `C` is finite.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

namespace Langlands.QuotientIntegration

open Langlands.TraceFormula

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H]

/-- The centralizer of an element of a cocompact discrete subgroup is the product of its
intersection with the subgroup and a compact subset of the centralizer. -/
theorem exists_isCompact_centralizer_cover (Γ : Subgroup H) [DiscreteTopology Γ]
    [CompactSpace (LeftQuotient Γ)] (γ₀ : H) (hγ₀ : γ₀ ∈ Γ) :
    ∃ K : Set H, IsCompact K ∧ ∀ c ∈ twistedCentralizer (MonoidHom.id H) γ₀,
      ∃ g ∈ Γ, g ∈ twistedCentralizer (MonoidHom.id H) γ₀ ∧ g⁻¹ * c ∈ K := by
  classical
  obtain ⟨Ω, hΩ, hcover⟩ := exists_isCompact_mul_eq_univ Γ
  have hΓ : IsClosed (Γ : Set H) := Subgroup.isClosed_of_discreteTopology
  let conj : H → H := fun k => k * γ₀ * k⁻¹
  have hconj : Continuous conj := (continuous_id.mul continuous_const).mul continuous_inv
  let T : Set Γ := Subtype.val ⁻¹' (conj '' Ω)
  have hT : T.Finite :=
    (hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage (hΩ.image hconj)).finite_of_discrete
  let rep : Γ → H := fun t =>
    if h : ∃ γ ∈ Γ, γ⁻¹ * γ₀ * γ = t.val then h.choose else 1
  have hrep (t : Γ) (h : ∃ γ ∈ Γ, γ⁻¹ * γ₀ * γ = t.val) :
      rep t ∈ Γ ∧ (rep t)⁻¹ * γ₀ * rep t = t.val := by
    change (if h : ∃ γ ∈ Γ, γ⁻¹ * γ₀ * γ = t.val then h.choose else 1) ∈ Γ ∧
      (if h : ∃ γ ∈ Γ, γ⁻¹ * γ₀ * γ = t.val then h.choose else 1)⁻¹ * γ₀ *
        (if h : ∃ γ ∈ Γ, γ⁻¹ * γ₀ * γ = t.val then h.choose else 1) = t.val
    split_ifs
    exact h.choose_spec
  refine ⟨⋃ t ∈ hT.toFinset, (fun k => rep t * k) '' Ω,
    hT.toFinset.isCompact_biUnion fun t _ => hΩ.image (continuous_const_mul (rep t)), ?_⟩
  intro c hc
  have hcmem : c ∈ (Γ : Set H) * Ω := hcover ▸ Set.mem_univ c
  obtain ⟨γ, hγ, k, hk, rfl⟩ := Set.mem_mul.mp hcmem
  have hc' : (γ * k)⁻¹ * γ₀ * (γ * k) = γ₀ := by
    simpa only [mem_twistedCentralizer, MonoidHom.id_apply] using hc
  have hconjeq : γ⁻¹ * γ₀ * γ = k * γ₀ * k⁻¹ := by
    calc
      γ⁻¹ * γ₀ * γ = k * ((γ * k)⁻¹ * γ₀ * (γ * k)) * k⁻¹ := by group
      _ = k * γ₀ * k⁻¹ := by rw [hc']
  let t : Γ := ⟨γ⁻¹ * γ₀ * γ, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hγ₀) hγ⟩
  have htT : t ∈ T := ⟨k, hk, hconjeq.symm⟩
  obtain ⟨hrΓ, hrt⟩ := hrep t ⟨γ, hγ, rfl⟩
  change (rep t)⁻¹ * γ₀ * rep t = γ⁻¹ * γ₀ * γ at hrt
  refine ⟨γ * (rep t)⁻¹, Γ.mul_mem hγ (Γ.inv_mem hrΓ), ?_, ?_⟩
  · rw [mem_twistedCentralizer, MonoidHom.id_apply]
    calc
      (γ * (rep t)⁻¹)⁻¹ * γ₀ * (γ * (rep t)⁻¹) =
          rep t * (γ⁻¹ * γ₀ * γ) * (rep t)⁻¹ := by group
      _ = rep t * ((rep t)⁻¹ * γ₀ * rep t) * (rep t)⁻¹ := by rw [hrt]
      _ = γ₀ := by group
  · apply Set.mem_iUnion₂.mpr
    refine ⟨t, hT.mem_toFinset.mpr htT, k, hk, ?_⟩
    change rep t * k = (γ * (rep t)⁻¹)⁻¹ * (γ * k)
    group

/-- For an element of a cocompact discrete subgroup, the quotient of its centralizer by the
intersection with the subgroup is compact. -/
theorem compactSpace_leftQuotient_centralizer (Γ : Subgroup H) [DiscreteTopology Γ]
    [CompactSpace (LeftQuotient Γ)] (γ₀ : H) (hγ₀ : γ₀ ∈ Γ) :
    CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) γ₀))) := by
  obtain ⟨K, hK, hcover⟩ := exists_isCompact_centralizer_cover Γ γ₀ hγ₀
  let C := twistedCentralizer (MonoidHom.id H) γ₀
  have hC : IsClosed (C : Set H) :=
    isClosed_twistedCentralizer (MonoidHom.id H) continuous_id γ₀
  let K' : Set C := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := hC.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have himage : leftQuotientMap (Γ.subgroupOf C) '' K' = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      obtain ⟨g, hgΓ, hgC, hgK⟩ := hcover c.val c.property
      let gC : C := ⟨g, hgC⟩
      refine ⟨gC⁻¹ * c, hgK, ?_⟩
      apply Quotient.sound
      refine QuotientGroup.rightRel_apply.mpr ?_
      change c * (gC⁻¹ * c)⁻¹ ∈ Γ.subgroupOf C
      have he : c * (gC⁻¹ * c)⁻¹ = gC := by group
      rw [he]
      exact hgΓ
  exact ⟨himage ▸ hK'.image (leftQuotient_isOpenQuotientMap (Γ.subgroupOf C)).continuous⟩

/-- A regular measure on the compact quotient of a centralizer by its intersection with a
cocompact discrete subgroup is finite. -/
theorem measure_univ_ne_top_of_cocompact_centralizer (Γ : Subgroup H) [DiscreteTopology Γ]
    [CompactSpace (LeftQuotient Γ)] (γ₀ : H) (hγ₀ : γ₀ ∈ Γ)
    [MeasurableSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) γ₀)))]
    (ν : Measure (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) γ₀))))
    [ν.Regular] : ν Set.univ ≠ ⊤ := by
  have := compactSpace_leftQuotient_centralizer Γ γ₀ hγ₀
  exact isCompact_univ.measure_lt_top.ne

end Langlands.QuotientIntegration
