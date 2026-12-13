import Langlands.BaseChange.Unitary.SimilitudeStableFunctionals

/-! # Products of regular orbital families -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis MeasureTheory MeasureTheory.Measure
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary.ChartOrbitalFamily

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {I : Type*} [Fintype I] {G : I → Type*} [∀ i, Group (G i)]
  {τ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
  (hτ : ∀ g i, τ g i = θ i (g i)) {X : ∀ i, Set (G i)} {Y : Set (∀ i, G i)}
  (hY : ∀ y, y ∈ Y ↔ ∀ i, y i ∈ X i)

/-- Index the representatives by a tuple of indices in the factors. -/
def productReps [DecidableEq I] (r : ∀ i, ConjugacyRepresentatives (θ i) (X i)) :
    ConjugacyRepresentatives τ Y := by
  let e := Fintype.equivFin (∀ i, Fin (r i).count)
  refine { count := Fintype.card (∀ i, Fin (r i).count)
           rep := fun k => ⟨fun i => ((r i).rep (e.symm k i)).val,
             (hY _).mpr fun i => ((r i).rep _).property⟩
           covers := ?_
           distinct := ?_ }
  · intro y
    choose k g _ hg using fun i => (r i).covers ⟨y.val i, (hY _).mp y.property i⟩
    refine ⟨e k, g, Subgroup.mem_top _, ?_⟩
    funext i
    change (g i)⁻¹ * ((r i).rep (e.symm (e k) i)).val * τ g i = _
    rw [hτ, Equiv.symm_apply_apply]
    exact hg i
  · rintro k l ⟨g, -, hg⟩
    apply e.symm.injective
    funext i
    refine (r i).distinct _ _ ⟨g i, Subgroup.mem_top _, ?_⟩
    have he := congrFun hg i
    simp only [Pi.mul_apply, Pi.inv_apply, hτ] at he
    exact he

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {μ : ∀ i, Measure (G i)} [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
  (hθ : ∀ i, Continuous (θ i)) (r : ∀ i, ChartOrbitalFamily (θ i) (μ i) (X i))

private structure ProductOrbit (τ : (∀ i, G i) →* ∀ i, G i)
    (r : ∀ i, ChartOrbitalFamily (θ i) (μ i) (X i)) (x : ∀ i, X i) where
  centralizer : Measure (twistedCentralizer τ (fun i => (x i).val))
  haar : centralizer.IsHaarMeasure
  right : centralizer.IsMulRightInvariant
  quotient : Measure (LeftQuotient (twistedCentralizer τ (fun i => (x i).val)))
  compatible : letI := right
    IsCompatible _ (Measure.pi μ) centralizer quotient
  map_eq : centralizer.map Subtype.val =
    Measure.pi fun i => ((r i).measures.centralizer (x i)).map Subtype.val
  integrable (f : SchwartzBruhat (∀ i, G i)) :
    Integrable (chartOrbitLinear τ (fun i => (x i).val) f) quotient
  formula (f : ∀ i, SchwartzBruhat (G i)) :
    twistedOrbitalIntegral τ (fun i => (x i).val) quotient (SchwartzBruhat.piTensor f) =
      ∏ i, twistedOrbitalIntegral (θ i) (x i).val ((r i).measures.quotient (x i)) (f i)

include hτ hθ in
private theorem productOrbit_exists (x : ∀ i, X i) : Nonempty (ProductOrbit τ r x) := by
  let y := fun i => (x i).val
  let T := twistedCentralizer τ y
  let S := fun i => twistedCentralizer (θ i) (y i)
  have hT (g : ∀ i, G i) : g ∈ T ↔ ∀ i, g i ∈ S i := by
    change g⁻¹ * y * τ g = y ↔ ∀ i, (g i)⁻¹ * y i * θ i (g i) = y i
    rw [funext_iff]
    simp only [Pi.mul_apply, Pi.inv_apply, hτ]
  have hS (i) : IsClosed (S i : Set (G i)) := isClosed_twistedCentralizer _ (hθ i) _
  let a := fun i => (r i).measures.quotient (x i)
  obtain ⟨m, hm, hm', hmap, b, hb, hp⟩ := exists_compatible_piLeftQuotient S T hT hS μ
    (fun i => (r i).measures.centralizer (x i)) (fun i => (r i).measures.haar _)
    (fun i => (r i).measures.rightInvariant _) a (fun i => (r i).measures.compatible _)
  have : ∀ i, T2Space (LeftQuotient (S i)) := fun i => leftQuotient_t2Space _ (hS i)
  have : ∀ i, LocallyCompactSpace (LeftQuotient (S i)) := fun i => leftQuotient_locallyCompactSpace _
  have : ∀ i, SecondCountableTopology (LeftQuotient (S i)) := fun i =>
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap (S i))
  have (i : I) : ((r i).measures.centralizer (x i)).IsMulRightInvariant := (r i).measures.rightInvariant (x i)
  have : ∀ i, (a i).Regular := fun i => ((r i).measures.compatible (x i)).regular
  have : ∀ i, SigmaFinite (a i) := fun i => inferInstance
  let e := piLeftQuotientHomeomorph S T hT
  let Φ (f : ∀ i, SchwartzBruhat (G i)) (i : I) := chartOrbitLinear (θ i) (y i) (f i)
  have he (f : ∀ i, SchwartzBruhat (G i)) : chartOrbitLinear τ y (SchwartzBruhat.piTensor f) =
      (fun z => ∏ i, Φ f i (z i)) ∘ e := by
    funext z
    induction z using Quotient.inductionOn with
    | h g =>
      change (∏ i, f i ((g i)⁻¹ * y i * τ g i)) = ∏ i, f i ((g i)⁻¹ * y i * θ i (g i))
      simp only [hτ]
  refine ⟨⟨m, hm, hm', b, hb, hmap, ?_, ?_⟩⟩
  · intro F
    have hspan : F ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := G))) := by
      rw [SchwartzBruhat.span_piTensor]
      exact Submodule.mem_top
    change Integrable (chartOrbitLinear τ y F) b
    induction hspan using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨f, rfl⟩ := hF
      rw [he]
      exact hp.integrable_comp_of_integrable
        (Integrable.fintype_prod_dep (fun i => (r i).integrable (x i) (f i)))
    | zero => rw [map_zero]; exact integrable_zero _ _ _
    | add _ _ _ _ hf hg => rw [map_add]; exact hf.add hg
    | smul c _ _ hf => rw [map_smul]; exact hf.smul c
  · intro f
    change (∫ z, chartOrbitLinear τ y (SchwartzBruhat.piTensor f) z ∂b) = _
    rw [he]
    exact (hp.integral_comp e.measurableEmbedding (fun z => ∏ i, Φ f i (z i))).trans
      (integral_fintype_prod_eq_prod (μ := a) (Φ f))

include hτ hθ hY in
/-- The centralizer measures of the product family are products after inclusion,
and the stable sum of a pure tensor is the product of the stable sums. -/
theorem exists_product : ∃ R : ChartOrbitalFamily τ (Measure.pi μ) Y,
    (∀ x : Y, (R.measures.centralizer x).map Subtype.val = Measure.pi fun i =>
      ((r i).measures.centralizer ⟨x.val i, (hY _).mp x.property i⟩).map Subtype.val) ∧
    ∀ f : ∀ i, SchwartzBruhat (G i), R.stableLinear (SchwartzBruhat.piTensor f) =
      ∏ i, (r i).stableLinear (f i) := by
  classical
  let p (x : Y) := Classical.choice (productOrbit_exists hτ hθ r
    (fun i => ⟨x.val i, (hY _).mp x.property i⟩))
  let reps := productReps hτ hY (fun i => (r i).reps)
  let o : RegularOrbitalMeasures τ (Measure.pi μ) Y :=
    { centralizer := fun x => (p x).centralizer
      quotient := fun x => (p x).quotient
      haar := fun x => (p x).haar
      rightInvariant := fun x => (p x).right
      compatible := fun x => (p x).compatible }
  let R : ChartOrbitalFamily τ (Measure.pi μ) Y := ⟨reps,o,fun x => (p x).integrable⟩
  refine ⟨R, fun x => (p x).map_eq, fun f => ?_⟩
  let J := ∀ i, Fin (r i).reps.count
  let e := Fintype.equivFin J
  let term (i : I) (j : Fin (r i).reps.count) := twistedOrbitalIntegral (θ i)
    ((r i).reps.rep j).val ((r i).measures.quotient ((r i).reps.rep j)) (f i)
  change (∑ j : Fin (Fintype.card J), twistedOrbitalIntegral τ (reps.rep j).val
    (o.quotient (reps.rep j)) (SchwartzBruhat.piTensor f)) = ∏ i, ∑ j, term i j
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e.symm _ _ fun j => (p (reps.rep j)).formula f

end Langlands.BaseChange.Unitary.ChartOrbitalFamily
