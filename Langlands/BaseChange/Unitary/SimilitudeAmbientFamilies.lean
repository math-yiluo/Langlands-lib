import Langlands.BaseChange.Unitary.SimilitudeStableProducts
import Langlands.BaseChange.Unitary.SimilitudeChartRefinement
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre
import Langlands.BaseChange.Unitary.SimilitudeChartAssociatedCentralizers
import Batteries.Tactic.OpenPrivate

/-! # Product orbital families with prescribed multipliers -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis MeasureTheory MeasureTheory.Measure
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

namespace ChartOrbitalFamily

open private productOrbit_exists from Langlands.BaseChange.Unitary.SimilitudeStableProducts
open private ProductOrbit.centralizer ProductOrbit.quotient ProductOrbit.haar ProductOrbit.right
  ProductOrbit.compatible ProductOrbit.integrable ProductOrbit.map_eq ProductOrbit.formula
  from Langlands.BaseChange.Unitary.SimilitudeStableProducts

variable {I : Type*} [Fintype I] [DecidableEq I] {G : I → Type*} [∀ i, Group (G i)]
  {τ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
  (hτ : ∀ g i, τ g i = θ i (g i)) {X : ∀ i, Set (G i)} {Y : Set (∀ i, G i)}
  (hY : ∀ y, y ∈ Y ↔ ∀ i, y i ∈ X i)
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {μ : ∀ i, Measure (G i)} [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
  (hθ : ∀ i, Continuous (θ i)) (r : ∀ i, ChartOrbitalFamily (θ i) (μ i) (X i))

private def orbit (x : Y) := Classical.choice (productOrbit_exists hτ hθ r
    (fun i => ⟨x.val i, (hY _).mp x.property i⟩))

/-- The product family with its specified representatives. -/
def product : ChartOrbitalFamily τ (Measure.pi μ) Y where
  reps := productReps hτ hY (fun i => (r i).reps)
  measures :=
    { centralizer := fun x => ProductOrbit.centralizer (orbit hτ hY hθ r x)
      quotient := fun x => ProductOrbit.quotient (orbit hτ hY hθ r x)
      haar := fun x => ProductOrbit.haar (orbit hτ hY hθ r x)
      rightInvariant := fun x => ProductOrbit.right (orbit hτ hY hθ r x)
      compatible := fun x => ProductOrbit.compatible (orbit hτ hY hθ r x) }
  integrable x := ProductOrbit.integrable (orbit hτ hY hθ r x)

theorem product_rep (k) (i : I) : ∃ j, ((product hτ hY hθ r).reps.rep k).val i =
    ((r i).reps.rep j).val := ⟨(Fintype.equivFin (∀ l, Fin (r l).reps.count)).symm k i,rfl⟩

theorem product_map (x : Y) : ((product hτ hY hθ r).measures.centralizer x).map Subtype.val =
    Measure.pi fun i => ((r i).measures.centralizer ⟨x.val i, (hY _).mp x.property i⟩).map Subtype.val :=
  ProductOrbit.map_eq (orbit hτ hY hθ r x)

theorem product_stableLinear (f : ∀ i, SchwartzBruhat (G i)) :
    (product hτ hY hθ r).stableLinear (SchwartzBruhat.piTensor f) =
      ∏ i, (r i).stableLinear (f i) := by
  let R := product hτ hY hθ r
  let J := ∀ i, Fin (r i).reps.count
  let e := Fintype.equivFin J
  let term (i : I) (j : Fin (r i).reps.count) := twistedOrbitalIntegral (θ i)
    ((r i).reps.rep j).val ((r i).measures.quotient ((r i).reps.rep j)) (f i)
  change (∑ j : Fin (Fintype.card J), twistedOrbitalIntegral τ (R.reps.rep j).val
    (R.measures.quotient (R.reps.rep j)) (SchwartzBruhat.piTensor f)) = ∏ i, ∑ j, term i j
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e.symm _ _ fun j => ProductOrbit.formula (orbit hτ hY hθ r (R.reps.rep j)) f

end ChartOrbitalFamily

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {γ : D.base.G}

/-- Hilbert 90 permits choosing the twisted representatives with a fixed multiplier. -/
theorem exists_stableFamilies_multiplier (hγ : D.base.IsRegularSemisimple γ)
    (μ : Measure (D.base.centralizer γ)) [μ.IsHaarMeasure]
    (b : D.extension.Lˣ) (hb : b ∈ D.upper.multiplier.range)
    (hn : D.scalarNorm b = D.base.multiplier γ) :
    ∃ r : D.StableFamilies hγ μ, ∀ j, D.upper.multiplier (r.twisted.reps.rep j).val = b := by
  obtain ⟨r⟩ := D.nonempty_stableFamilies hγ μ
  have h (δ : {δ | D.IsNormOf γ δ}) : ∃ y : {δ | D.IsNormOf γ δ},
      y.val ∈ {y | D.upper.multiplier y = b} ∧
        IsTwistedConjugate ⊤ D.action.toMonoidHom δ.val y.val := by
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := D.exists_range_multiplier_coboundary_eq
      (b / D.upper.multiplier δ.val) (D.upper.multiplier.range.div_mem hb ⟨δ.val,rfl⟩)
      (by rw [map_div, hn, δ.property.1, div_self'])
    refine ⟨⟨_,D.isNormOf_twistedConj δ.property g⟩, ?_, g, Subgroup.mem_top _,rfl⟩
    change D.upper.multiplier (twistedConj D.action g δ.val) = b
    rw [twistedConj_apply, map_mul, map_mul, map_inv, D.action_multiplier]
    rw [div_eq_mul_inv,div_eq_mul_inv] at hg
    exact (show _ = D.upper.multiplier δ.val *
      (Units.map D.generator.toRingEquiv.toMonoidHom (D.upper.multiplier g) *
        (D.upper.multiplier g)⁻¹) by ac_rfl).trans (by rw [hg, mul_comm, mul_assoc, inv_mul_cancel, mul_one])
  obtain ⟨s,hs⟩ := exists_representatives_in r.twisted.reps _ h
  exact ⟨{r with twisted := {r.twisted with reps := s}}, hs⟩

end UnramifiedSimilitudeDatum

namespace ChartOrbitalFamily

variable {I : Type*} [Fintype I] {G T : I → Type*} [∀ i, Group (G i)] [∀ i, Group (T i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, TopologicalSpace (T i)]
  {τ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
  (hτ : ∀ g i, τ g i = θ i (g i)) (x : ∀ i, G i)
  (e : ∀ i, T i ≃ₜ* twistedCentralizer (θ i) (x i))

/-- Assemble the individual continuous centralizer isomorphisms. -/
def productTransport : (∀ i, T i) ≃ₜ* twistedCentralizer τ x :=
  (piContinuousMulEquiv e).trans ((piSubgroupEquiv _ _ (by
    intro g
    simp only [mem_twistedCentralizer, funext_iff, Pi.mul_apply, Pi.inv_apply, hτ])).symm)

omit [Fintype I] [∀ i, IsTopologicalGroup (G i)] in
theorem productTransport_apply (t : ∀ i, T i) (i : I) :
    (productTransport hτ x e t).val i = (e i (t i)).val := rfl

variable [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]

theorem productTransport_preserving (hθ : ∀ i, Continuous (θ i))
    (m : ∀ i, Measure (T i)) [∀ i, SigmaFinite (m i)]
    (a : ∀ i, Measure (twistedCentralizer (θ i) (x i)))
    (ha : ∀ i, (a i).IsHaarMeasure) (he : ∀ i, a i = (m i).map (e i))
    (b : Measure (twistedCentralizer τ x))
    (hb : b.map Subtype.val = Measure.pi (fun i => (a i).map Subtype.val)) :
    MeasurePreserving (productTransport hτ x e) (Measure.pi m) b := by
  have hc : Continuous τ := continuous_pi fun i => by
    simp only [hτ]
    exact (hθ i).comp (continuous_apply i)
  have hf : Measurable (productTransport hτ x e) := (productTransport hτ x e).continuous.measurable
  have hC (i : I) := isClosed_twistedCentralizer (θ i) (hθ i) (x i)
  have (i : I) : LocallyCompactSpace (twistedCentralizer (θ i) (x i)) := (hC i).locallyCompactSpace
  have (i : I) : SecondCountableTopology (twistedCentralizer (θ i) (x i)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have (i : I) : SigmaFinite ((a i).map Subtype.val) :=
    (hC i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
  refine ⟨hf, (isClosed_twistedCentralizer _ hc x).isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective ?_⟩
  erw [hb,Measure.map_map measurable_subtype_coe hf]
  let f (i : I) := fun t => (e i t).val
  have hm (i : I) : Measurable (f i) := measurable_subtype_coe.comp (e i).continuous.measurable
  have eq (i : I) : (m i).map (f i) = (a i).map Subtype.val := by
    rw [he,Measure.map_map measurable_subtype_coe (show Measurable (e i) from (e i).continuous.measurable)]
    rfl
  have (i : I) : SigmaFinite ((m i).map (f i)) := by rw [eq]; infer_instance
  rw [← funext eq]
  exact Measure.pi_map_pi (fun i => (hm i).aemeasurable)

end ChartOrbitalFamily
end Langlands.BaseChange.Unitary
