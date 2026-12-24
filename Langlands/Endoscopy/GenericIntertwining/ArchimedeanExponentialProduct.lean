import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionSum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReverseChart
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductMeasure

/-! # Product measures on the Weyl quotient in exponential coordinates -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

namespace ContractingChart

variable {E F D N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group N] [TopologicalSpace N] (C : ContractingChart E N) (e : (F × D) ≃L[ℝ] E)

/-- Multiply the two coordinate factors, using the chart to return to the sum space. -/
def factor (x : F × D) : E := C.law (e (x.1,0), e (0,x.2))

theorem measurePreserving_factor [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [MeasurableSpace D]
    {ρ : Measure (F × D)} {μ : Measure E} [IsAddHaarMeasure μ]
    (h : MeasurePreserving e ρ μ)
    (hd : ∀ t, ∃ (l : F ≃L[ℝ] F) (r : D ≃L[ℝ] D), ∀ x y,
      e (l x, r y) = C.δ t (e (x,y))) (hb : Function.Bijective (C.factor e)) :
    MeasurePreserving (C.factor e) ρ μ := by
  let L := e.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ F D).comp
    ((ContinuousLinearMap.fst ℝ F D).comp e.symm.toContinuousLinearMap))
  let R := e.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ F D).comp
    ((ContinuousLinearMap.snd ℝ F D).comp e.symm.toContinuousLinearMap))
  have hl (x : F) (y : D) : L (e (x,y)) = e (x,0) := by
    change e ((e.symm (e (x,y))).1,0) = _
    rw [e.symm_apply_apply]
  have hr (x : F) (y : D) : R (e (x,y)) = e (0,y) := by
    change e (0,(e.symm (e (x,y))).2) = _
    rw [e.symm_apply_apply]
  have hg : MeasurePreserving (fun x => C.law (L x,R x)) μ μ := by
    apply C.measurePreserving_law μ L R
    · intro z
      obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
      rw [hl, hr, ← map_add]
      simp
    · intro t z
      obtain ⟨l,r,he⟩ := hd t
      obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
      rw [← he, hl, hl, ← he, map_zero]
    · intro t z
      obtain ⟨l,r,he⟩ := hd t
      obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
      rw [← he, hr, hr, ← he, map_zero]
    · exact hb.comp e.symm.bijective
  have he : C.factor e = (fun x => C.law (L x,R x)) ∘ e := by
    funext ⟨x,y⟩
    rw [Function.comp_apply, hl, hr]
    rfl
  rw [he]
  exact hg.comp h

end ContractingChart

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Product

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q S} {c : WeylLift P S}
  (p : Product a b c) (h : a.NoCancellation b)

/-- Choose the unique representatives in the complements for the two factors. -/
def oppositeProduct : Product a b c :=
  h.product a.hasOppositeRepresentatives b.hasOppositeRepresentatives p.z p.rep

theorem exponential_left (X : a.reverseSpace) :
    ((c.reverseExpHomeomorph (p.inversionSum h (X,0))).val : G) =
      b.rep * ((a.reverseExpHomeomorph X).val : G) * b.rep⁻¹ := by
  apply R.isEmbedding.injective
  rw [c.toUnits_reverseExpHomeomorph, p.coe_inversionSum, Submodule.coe_zero, add_zero,
    R.ad_apply, expUnit_conj, map_mul, map_mul, map_inv, a.toUnits_reverseExpHomeomorph]

theorem exponential_right (Y : b.reverseSpace) :
    ((c.reverseExpHomeomorph (p.inversionSum h (0,Y))).val : G) =
      ((b.reverseExpHomeomorph Y).val : G) := by
  apply R.isEmbedding.injective
  rw [c.toUnits_reverseExpHomeomorph, p.coe_inversionSum, Submodule.coe_zero, map_zero,
    zero_add, b.toUnits_reverseExpHomeomorph]

theorem chart_expDomain :
    (p.oppositeProduct h).chart ∘ Prod.map a.expDomain b.expDomain =
      c.expDomain ∘ c.reverseChart.factor (p.inversionSum h) := by
  funext ⟨X,Y⟩
  let e := p.inversionSum h
  have hu : (p.oppositeProduct h).u (a.expDomain X) = (a.reverseExpHomeomorph X).val := by
    exact congrArg Subtype.val ((a.complementEquiv _).symm_apply_apply _)
  have hv : (p.oppositeProduct h).v (b.expDomain Y) = (b.reverseExpHomeomorph Y).val := by
    exact congrArg Subtype.val ((b.complementEquiv _).symm_apply_apply _)
  change Quotient.mk _ (⟨_, (p.oppositeProduct h).mem (a.expDomain X) (b.expDomain Y)⟩ :
      radical S) = c.complementHomeomorph c.hasOppositeRepresentatives (c.reverseExpHomeomorph
        (c.reverseExpHomeomorph.symm (c.reverseExpHomeomorph (e (X,0)) *
          c.reverseExpHomeomorph (e (0,Y)))))
  rw [Homeomorph.apply_symm_apply, c.complementHomeomorph_apply]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  simp only [Subgroup.coe_mul, hu, hv, e, p.exponential_left, p.exponential_right]

theorem bijective_factor : Function.Bijective (c.reverseChart.factor (p.inversionSum h)) := by
  have he : c.reverseChart.factor (p.inversionSum h) = c.expDomain.symm ∘
      ((p.oppositeProduct h).chart ∘ Prod.map a.expDomain b.expDomain) := by
    rw [p.chart_expDomain h]
    funext x
    simp
  rw [he]
  exact c.expDomain.symm.bijective.comp ((h.productEquiv a.hasOppositeRepresentatives
    b.hasOppositeRepresentatives p.z p.rep).bijective.comp
      (a.expDomain.prodCongr b.expDomain).bijective)

variable [MeasurableSpace a.reverseSpace] [BorelSpace a.reverseSpace]
  [MeasurableSpace b.reverseSpace] [BorelSpace b.reverseSpace]
  [MeasurableSpace c.reverseSpace] [BorelSpace c.reverseSpace]
  [MeasurableSpace a.domain] [BorelSpace a.domain]
  [MeasurableSpace b.domain] [BorelSpace b.domain]
  [MeasurableSpace c.domain] [BorelSpace c.domain]

theorem measurePreserving_expDomain {μ : Measure a.reverseSpace} {η : Measure b.reverseSpace}
    {ξ : Measure c.reverseSpace} [SFinite η] [IsAddHaarMeasure ξ]
    (he : MeasurePreserving (p.inversionSum h) (μ.prod η) ξ) :
    MeasurePreserving (p.oppositeProduct h).chart
      ((μ.map a.expDomain).prod (η.map b.expDomain)) (ξ.map c.expDomain) := by
  have := a.countableBase_domain
  have := b.countableBase_domain
  have hp : Measurable (p.oppositeProduct h).chart := (h.productHomeomorph
    a.hasOppositeRepresentatives b.hasOppositeRepresentatives p.z p.rep).measurable
  have hf := c.reverseChart.measurePreserving_factor (p.inversionSum h) he
    (fun t => ⟨a.reverseSplitAd (b.split (t • -S.regularElement)),
      b.reverseSplitAd (t • -S.regularElement), p.inversionSum_split h _⟩) (p.bijective_factor h)
  refine ⟨hp, ?_⟩
  rw [Measure.map_prod_map μ η a.expDomain.measurable b.expDomain.measurable,
    Measure.map_map hp (a.expDomain.measurable.prodMap b.expDomain.measurable),
    p.chart_expDomain h, ← Measure.map_map c.expDomain.measurable hf.measurable, hf.map_eq]

omit [MeasurableSpace c.reverseSpace] [BorelSpace c.reverseSpace] in
theorem map_chart_expDomain (μ : Measure a.reverseSpace) (η : Measure b.reverseSpace)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure η] :
    ((μ.map a.expDomain).prod (η.map b.expDomain)).map (p.oppositeProduct h).chart =
      (μ.prod η).map (c.expDomain ∘ p.inversionSum h) := by
  let : MeasurableSpace c.reverseSpace := borel _
  have : BorelSpace c.reverseSpace := ⟨rfl⟩
  have hm : MeasurePreserving (p.inversionSum h) (μ.prod η) ((μ.prod η).map (p.inversionSum h)) :=
    ⟨(p.inversionSum h).continuous.measurable, rfl⟩
  rw [(p.measurePreserving_expDomain h hm).map_eq, Measure.map_map c.expDomain.measurable
    hm.measurable]

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
