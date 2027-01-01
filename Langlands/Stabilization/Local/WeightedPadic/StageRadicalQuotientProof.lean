import Langlands.Stabilization.Local.WeightedPadic.StageRadicalQuotient
import Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoordinates
import Langlands.BruhatTits.Unipotent.CocharacterContraction

/-! # Change of radical quotient for a fixed inner refinement -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer StandardChart QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open Plancherel.DynamicOppositeStandardIntertwining
open BruhatTits.DynamicUnipotentContainment
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace StageQuotient

section Comparison
variable {G B : Type} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [IsTopologicalGroup G] [IsTopologicalGroup B] (H : Subgroup G) (J : Subgroup B)

/-- A continuous choice of a smaller representative modulo the larger subgroup
suffices for continuity of the inverse. -/
private theorem homeo (f : G →* B) (hf : Continuous f) (h : ∀ x, f x ∈ J ↔ x ∈ H)
    (r : B → G) (hr : Continuous r) (he : ∀ y, y * (f (r y))⁻¹ ∈ J) :
    ∃ j : LeftQuotient H ≃ₜ LeftQuotient J,
      ∀ x, j (leftQuotientMap H x) = leftQuotientMap J (f x) := by
  have rel (x y : G) : QuotientGroup.rightRel J (f x) (f y) ↔ QuotientGroup.rightRel H x y := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, h]
  let g : LeftQuotient H → LeftQuotient J := Quotient.lift (leftQuotientMap J ∘ f)
    (fun x y hxy => Quotient.sound ((rel x y).mpr hxy))
  have hg : Function.Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound ((rel x y).mp (Quotient.exact e))
  have hs (y : B) : g (leftQuotientMap H (r y)) = leftQuotientMap J y :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (he y))
  let e := Equiv.ofBijective g ⟨hg, fun y => by
    induction y using Quotient.inductionOn with
    | _ y => exact ⟨_,hs y⟩⟩
  have hi : e.symm ∘ leftQuotientMap J = leftQuotientMap H ∘ r :=
    funext fun y => e.symm_apply_eq.mpr (hs y).symm
  refine ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ },fun _ => rfl⟩
  · exact (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
      ((leftQuotient_isOpenQuotientMap J).continuous.comp hf)
  · apply (leftQuotient_isOpenQuotientMap J).isQuotientMap.continuous_iff.mpr
    change Continuous (e.symm ∘ leftQuotientMap J)
    rw [hi]
    exact (leftQuotient_isOpenQuotientMap H).continuous.comp hr

private theorem scale [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.Regular] [dh.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    (ρ : Measure (LeftQuotient H)) (ν : Measure (LeftQuotient J)) [ρ.Regular] [ν.Regular]
    (hρ : ρ ≠ 0) (hν : ν ≠ 0)
    (tρ : ∀ x, MeasurePreserving (rightTranslate H x) ρ ρ)
    (tν : ∀ y, MeasurePreserving (rightTranslate J y) ν ν)
    (f : G →* B) (j : LeftQuotient H ≃ₜ LeftQuotient J)
    (hj : ∀ x, j (leftQuotientMap H x) = leftQuotientMap J (f x)) :
    ∃ c : ℝ, 0 < c ∧ ρ.map j = ENNReal.ofReal c • ν := by
  have hmap : (ν.map j.symm).Regular := Measure.Regular.map j.symm
  have inv (x : G) : MeasurePreserving (rightTranslate H x) (ν.map j.symm) (ν.map j.symm) := by
    have eq : rightTranslate H x ∘ j.symm = j.symm ∘ rightTranslate J (f x) := by
      funext q
      obtain ⟨q,rfl⟩ := j.surjective q
      simp only [Function.comp_apply, j.symm_apply_apply]
      apply j.injective
      rw [j.apply_symm_apply]
      induction q using Quotient.inductionOn with
      | _ u =>
        change j (leftQuotientMap H (u * x)) = rightTranslate J (f x) (j (leftQuotientMap H u))
        rw [hj,hj,map_mul]
        rfl
    refine ⟨(tρ x).measurable, ?_⟩
    rw [Measure.map_map (tρ x).measurable j.symm.measurable, eq,
      ← Measure.map_map j.symm.measurable (tν (f x)).measurable, (tν (f x)).map_eq]
  obtain ⟨c,hc,eq⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH dh ρ (ν.map j.symm)
    hρ ((Measure.map_ne_zero_iff j.symm.measurable.aemeasurable).mpr hν) tρ inv
  refine ⟨c,hc,?_⟩
  rw [eq, Measure.map_smul _ j.measurable.aemeasurable, Measure.map_map j.measurable j.symm.measurable,
    show j ∘ j.symm = id from funext j.apply_symm_apply, Measure.map_id]

end Comparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {L L' : SourceLevi X M} {P P' : SourceLevi X N} {Q : SourceLevi M N}

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G

private theorem limit_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : Subgroup G) (hV : IsClosed (V : Set G)) (a b z : G)
    (ha : Tendsto (fun n : ℕ => z ^ n * a * (z ^ n)⁻¹) atTop (𝓝 1))
    (hb : Commute b z) (hz : ∀ n : ℕ, z ^ n * (a * b) * (z ^ n)⁻¹ ∈ V) : b ∈ V := by
  have hl := ha.mul_const b
  rw [one_mul] at hl
  apply hV.mem_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  have hx := hz n
  rw [← mul_assoc, mul_assoc _ b, (hb.pow_right n).inv_right.eq, ← mul_assoc] at hx
  exact hx

private theorem cocharacter_contraction (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G)
    (a b : G₀) (ha : a ∈ radical χ) (hb : b ∈ levi χ) :
    ∃ z : G₀, z ∈ levi χ ∧ Commute b z ∧
      Tendsto (fun n : ℕ => z ^ n * a * (z ^ n)⁻¹) atTop (𝓝 1) := by
  obtain ⟨t,ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  refine ⟨cocharPoint χ t, cocharPoint_mem_centralizer χ t, commute_cocharPoint χ hb t, ?_⟩
  apply tendsto_def.mpr
  intro W hW
  have hU : ({a} : Set G₀) ⊆ (radical χ : Set G₀) := Set.singleton_subset_iff.mpr ha
  exact (eventually_cocharPoint_pow_conj_mem_ambient χ t ht _ isCompact_singleton hU W hW).mono
    (fun _ hn => hn a rfl)

private theorem contracting (h : CommonLevi L L') (a : L.L.chart.U) (b : M₀) :
    ∃ z : G₀, z ∈ L'.L.chart.i.range ∧ Commute (L.L.chart.i b) z ∧
      Tendsto (fun n : ℕ => z ^ n * a.val * (z ^ n)⁻¹) atTop (𝓝 1) := by
  obtain ⟨χ,hχ⟩ := exists_presentation L
  have ha : a.val ∈ radical χ := by rw [← radical_eq hχ]; exact a.property
  have hb : L.L.chart.i b ∈ levi χ := (leviEquiv_val hχ b) ▸ (leviEquiv hχ b).property
  obtain ⟨z,hz,hc,hu⟩ := cocharacter_contraction (X := X) χ _ _ ha hb
  refine ⟨z,?_,hc,hu⟩
  obtain ⟨m,hm⟩ := (leviEquiv hχ).surjective ⟨z,hz⟩
  exact ⟨m, (common_inclusion h m).symm.trans ((leviEquiv_val hχ m).symm.trans
    (congrArg Subtype.val hm))⟩

private theorem trivial_factor (b : M₀) (hm : L'.L.chart.i b ∈ L'.L.chart.U) : b = 1 := by
  have eq : ordinary L' (b,1) = ordinary L' (1,⟨_,hm⟩) := by
    simp only [ordinary, Subgroup.coe_one, map_one, one_mul, mul_one]
  exact congrArg Prod.fst ((embedding L').injective eq)

/-- A product of an outer radical element and a Levi element lies in the other
outer radical only when the Levi element is trivial. -/
private theorem separate (h : CommonLevi L L') (a : L.L.chart.U) (b : M₀)
    (hab : a.val * L.L.chart.i b ∈ L'.L.chart.U) : b = 1 := by
  obtain ⟨z,hz,hc,hu⟩ := contracting h a b
  have hm : L.L.chart.i b ∈ L'.L.chart.U := by
    refine limit_mem L'.L.chart.U L'.L.chart.closed a.val (L.L.chart.i b) z hu hc ?_
    intro n
    obtain ⟨m,he⟩ := L'.L.chart.i.range.pow_mem hz n
    rw [← he]
    exact L'.L.chart.levi_conj_mem m ⟨_,hab⟩
  rw [common_inclusion h] at hm
  exact trivial_factor (L' := L') b hm

private theorem outer_le (r : RadicalProduct P L Q) : L.L.chart.U ≤ P.L.chart.U := by
  intro x hx
  exact (r x).mpr ⟨x,hx,1,Q.L.chart.U.one_mem,by rw [map_one,mul_one]⟩

private theorem lift_iff (h : CommonLevi L L') (r : RadicalProduct P L Q)
    (x : L'.L.chart.U) : x.val ∈ P.L.chart.U ↔ x.val ∈ L.L.chart.U := by
  refine ⟨fun hx => ?_,fun hx => outer_le r hx⟩
  obtain ⟨a,ha,b,_,he⟩ := (r _).mp hx
  have hb := separate h ⟨a,ha⟩ b (he ▸ x.property)
  rwa [he, hb, map_one, mul_one]

private theorem representative (h : CommonLevi L L') (r : RadicalProduct P L Q)
    (s : SameComposite P' L' Q) (r' : RadicalProduct P' L' Q) :
    ∃ p : P'.L.chart.U → L'.L.chart.U, Continuous p ∧
      ∀ x : P'.L.chart.U, x.val * (p x).val⁻¹ ∈ P.L.chart.U := by
  obtain ⟨⟨c,hc,_⟩,_⟩ := compositeRadical s r'
  refine ⟨fun x => (c.symm x).2, continuous_snd.comp c.symm.continuous, ?_⟩
  intro x
  obtain ⟨⟨v,u⟩,rfl⟩ := c.surjective x
  simp only [c.symm_apply_apply]
  rw [hc, mul_inv_cancel_right, ← common_inclusion h]
  exact (r _).mpr ⟨1,L.L.chart.U.one_mem,v.val,v.property,(one_mul _).symm⟩

end StageQuotient

open StageQuotient

theorem stageRadicalQuotient : StageRadicalQuotientStatement := by
  intro F _ _ _ _ _ X M N L L' P P' Q h _ _ s r r' m m'
  let f := Subgroup.inclusion (outer_le r')
  let H := L.L.chart.U.subgroupOf L'.L.chart.U
  let J := P.L.chart.U.subgroupOf P'.L.chart.U
  obtain ⟨p,hp,he⟩ := representative h r s r'
  obtain ⟨j,hj⟩ := homeo H J f (continuous_subtype_val.subtype_mk _) (lift_iff h r) p hp he
  refine ⟨j, fun u => ⟨f u,rfl,hj u⟩, ?_⟩
  let : LocallyCompactSpace L'.L.chart.U := L'.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace H := m.closed.locallyCompactSpace
  let : SecondCountableTopology L'.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace H := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : m.dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have := m.compat.regular
  have := m'.compat.regular
  exact scale H J m.closed m.dh m.ν m'.ν m.compat.nonzero m'.compat.nonzero
    m.compat.right_invariant m'.compat.right_invariant f j hj

end Langlands.Stabilization.Local.WeightedPadic
