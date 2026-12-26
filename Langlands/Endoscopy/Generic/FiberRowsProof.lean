import Langlands.Endoscopy.Generic.FiberRows
import Langlands.Endoscopy.Generic.FiberChartProof
import Langlands.Endoscopy.Generic.SkewOrbitClosedProof

/-! # Constructing the Lie orbital terms and summing over the twisted classes -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace Filter ActionOrbital
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f b r

private theorem term_of_stabilizer {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    {X : Type x} [TopologicalSpace X] [MulAction H X] (ξ : X) (w : ℂ)
    (C : Subgroup H) (hC : C = stabilizer H ξ)
    (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (q : Measure (LeftQuotient C)) (hq : IsCompatible C ν μC q)
    (v : LeftQuotient C → X) (hmk : ∀ j : H, v (Quotient.mk _ j) = j⁻¹ • ξ)
    (hv : Topology.IsClosedEmbedding v) :
    ∃ t : OrbitTerm ν X, t.x = ξ ∧ t.weight = w ∧
      ∀ φ : SchwartzBruhat X, t.integral φ = ∫ z, φ (v z) ∂q := by
  subst C
  have hreg := hq.regular
  have he (φ : SchwartzBruhat X) : orbitFunction H ξ φ = (φ : X → ℂ) ∘ v := by
    funext z
    induction z using Quotient.inductionOn with
    | h j => rw [Function.comp_apply, hmk]; rfl
  have hi (φ : SchwartzBruhat X) : Integrable (orbitFunction H ξ φ) q := by
    rw [he]
    exact (φ.continuous.comp hv.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_isClosedEmbedding hv)
  let t : OrbitTerm ν X := ⟨ξ, w, _, inferInstance, q,
    ⟨_, inferInstance, inferInstance, μC, inferInstance, inferInstance, hq⟩, hi⟩
  refine ⟨t, rfl, rfl, fun φ => ?_⟩
  change (∫ z, orbitFunction H ξ φ z ∂q) = _
  rw [he]
  rfl

set_option maxHeartbeats 1200000 in
theorem fiberRows : FiberRowsStatement.{g,h,x,a,f,b,r} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ _ ν _ _ θ ι V δ P u
    F _ _ _ _ A _ _ _ _ X _ _ _ _ _ _ σ i ρ e hθ hi hfix hd hf hu hσ h1 hinv hmul
    hnear hr hii hic hi0 hsk ha he hv hexp
  let ρ' := (Units.coeHom A).comp ρ
  have hr' : Function.Injective ρ' := fun _ _ h => hr (Units.ext h)
  have ha' (j : H) (v : X) : i (j • v) = ρ' j * i v * ρ' j⁻¹ := by
    change i (j • v) = (ρ j).val * i v * (ρ j⁻¹).val
    rw [map_inv, ha]
  obtain ⟨f, h0, hsub, _, htr, horb, hmiss⟩ := fiberChart (F := F) μ ν θ ι V δ P u i ρ' e
    hθ hi hfix hd hf hu hr' hii hic hi0 ha' he hv hexp
  refine ⟨f.source, f.open_source, h0, hsub, ?_⟩
  intro I T hT γ c k idx ξ hhit hexc
  have aux (n : Fin k) : ∃ t : OrbitTerm ν X, t.x = ξ n ∧
      t.weight = c * T.factor γ (T.rep γ (idx n)) / (δ : ℂ) ∧
      ∀ φ : SchwartzBruhat X, Function.support φ ⊆ f.source →
        let y := T.rep γ (idx n)
        twistedOrbitalIntegral θ.toMonoidHom y (T.quotientMeasure y) (tensorLift e P u φ) =
          (δ : ℂ)⁻¹ * t.integral φ := by
    obtain ⟨hx, ⟨p, hp, hpx⟩, hy⟩ := hhit n
    have hc := skewOrbitClosed σ ρ i hσ h1 hinv hmul hnear hic hii hsk ha p hp _ hpx
    have hn := hT γ (idx n)
    rw [hy] at hn ⊢
    obtain ⟨o, hm, hξ, _, hval⟩ := horb _ hx hc _ _ hn
    have hstab : twistedCentralizer (MonoidHom.id H) o.m = stabilizer H o.ξ := by
      rw [hm, hξ]
      ext j
      change j⁻¹ * e (ξ n) * j = e (ξ n) ↔ j • ξ n = ξ n
      have ht := htr _ hx _ hx (ι j)
      change (ι j)⁻¹ * ι (e (ξ n)) * θ (ι j) = ι (e (ξ n)) ↔ _ at ht
      rw [hfix, ← map_inv, ← map_mul, ← map_mul, hi.injective.eq_iff] at ht
      rw [ht]
      simp only [hi.injective.eq_iff, exists_eq_left]
      rw [inv_smul_eq_iff, eq_comm]
    obtain ⟨hhaar, hri, hq⟩ := o.normalized
    obtain ⟨t, ht, hw, hI⟩ := term_of_stabilizer ν o.ξ (c * T.factor γ (ι (e (ξ n))) / (δ : ℂ))
      _ hstab o.central o.quotient hq o.orbit o.orbit_mk o.closed
    refine ⟨t, ht.trans hξ, hw, fun φ hs => ?_⟩
    rw [hI]
    exact hval φ hs
  choose term hterm using aux
  refine ⟨term, hterm, fun φ hs => ?_⟩
  rw [OrbitRow.value, LinearMap.sum_apply, Finset.mul_sum]
  refine Fintype.sum_of_injective idx idx.injective _ _ (fun j hj => ?_) (fun n => ?_)
  · rw [hmiss _ _ (hexc j hj) φ hs, mul_zero, mul_zero]
  · obtain ⟨_, hw, hI⟩ := hterm n
    simp only [LinearMap.smul_apply, smul_eq_mul, hw, hI φ hs, div_eq_mul_inv, mul_assoc]

end Langlands.Endoscopy.Generic
