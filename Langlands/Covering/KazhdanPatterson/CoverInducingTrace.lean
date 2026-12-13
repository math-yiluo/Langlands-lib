import Langlands.Covering.KazhdanPatterson.CoverInducedTrace
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.BaseChange.TwistedInducedCharacterFormulaReduction
import Langlands.BaseChange.TwistedLocalDescent.Proof

/-! # Evaluation of the parabolic trace over a Levi character window -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis BaseChange ClosedSemidirect
open scoped NNReal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

attribute [local instance] subgroupMeas subgroupBorel subgroupSC

omit [SecondCountableTopology G] in
/-- Scaling a left Haar measure scales the trace by the same factor. -/
theorem trace_scale [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] (r : ℝ≥0) (h : μ = r • ν)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (f : SchwartzBruhat G) :
    Langlands.Character.distribution μ ρ hρ f = (r : ℂ) * Langlands.Character.distribution ν ρ hρ f := by
  rw [← smul_eq_mul, Langlands.Character.distribution_apply,
    Langlands.Character.distribution_apply, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  change Hecke.integratedAction μ ρ hρ.1 f = (r : ℂ) • Hecke.integratedAction ν ρ hρ.1 f
  ext v
  simp only [Hecke.integratedAction_apply, LinearMap.smul_apply]
  rw [h]
  simp only [AlgebraicIntegral.integral, Measure.smul_apply, Finset.smul_sum, smul_smul,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul]

/-- On a region where the Levi distribution is constant, inflation times a smooth factor
has trace given by integration against that factor. -/
theorem trace_inflation (T : Triple G) (hp : Continuous T.projection)
    [LocallyCompactSpace T.M] [LocallyCompactSpace T.P]
    (ν : Measure T.P) [ν.IsHaarMeasure] (μM : Measure T.M) [μM.IsHaarMeasure]
    {τ : Representation ℂ T.M V} (hτ : IsAdmissible τ)
    {ρ : Representation ℂ T.P V} (hρ : IsAdmissible ρ)
    (δ : T.P → ℂ) (hδ : IsLocallyConstant δ)
    (hact : ∀ p v, ρ p v = δ p • τ (T.projection p) v)
    (S : Set T.M) (a : ℂ)
    (ha : ∀ ψ : SchwartzBruhat T.M, Function.support ψ ⊆ S →
      Langlands.Character.distribution μM τ hτ ψ = a * ∫ m, ψ m ∂μM)
    (f : SchwartzBruhat T.P) (hf : ∀ p, f p ≠ 0 → T.projection p ∈ S) :
    Langlands.Character.distribution ν ρ hρ f = a * ∫ p, δ p * f p ∂ν := by
  have : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let d := T.isSemidirectDecomposition
  have hd : Continuous d.projection := by rwa [T.isSemidirectDecomposition_projection d]
  let e := d.coordinates hd
  have he (m : T.M) (u : T.U) : T.projection (e (m,u)) = m := by
    rw [← T.isSemidirectDecomposition_projection d]
    exact d.projection_mul m u
  let μU : Measure T.U := haar
  have : μU.IsHaarMeasure := by unfold μU; infer_instance
  let η := (μM.prod μU).map e
  have : η.IsHaarMeasure := d.coordinates_isHaarMeasure hd μM μU
  let w : SchwartzBruhat T.P := ⟨fun p => δ p * f p, hδ.mul f.locallyConstant,
    f.hasCompactSupport.mono (fun _ hx => right_ne_zero_of_mul hx)⟩
  let b := Hecke.TestFunction.pullback e w
  let ψ := b.partialIntegral μU
  have hs : Function.support ψ ⊆ S := by
    intro m hm
    by_contra hn
    have hz (u : T.U) : f (e (m,u)) = 0 := by
      by_contra h
      exact hn ((he m u) ▸ hf _ h)
    apply hm
    change (∫ u, δ (e (m,u)) * f (e (m,u)) ∂μU) = 0
    simp only [hz, mul_zero, integral_zero]
  have heq : Hecke.integratedAction η ρ hρ.1 f = Hecke.integratedAction μM τ hτ.1 ψ := by
    apply LinearMap.ext
    intro v
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro L
    simp only [Module.Dual.eval_apply, Hecke.integratedAction_dual]
    let F (p : T.P) := f p * L (ρ p v)
    have hF : Continuous F := by
      obtain ⟨J,hJ⟩ := hρ.1 v
      have hl : IsLocallyConstant (fun p => ρ p v) := by
        apply Induction.isLocallyConstant_of_mul_right J.toSubgroup J.isOpen
        intro x j hj
        rw [map_mul, Module.End.mul_apply, show ρ j v = v from hJ ⟨j,hj⟩]
      exact f.continuous.mul (hl.comp L).continuous
    have hi : Integrable (fun x => F (e x)) (μM.prod μU) :=
      (hF.comp e.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (e.isCompact_preimage.mpr f.hasCompactSupport) fun x hx => by
          have hx' : e x ∉ tsupport f := hx
          simp only [Function.comp_apply, F, image_eq_zero_of_notMem_tsupport hx', zero_mul])
    change (∫ p, F p ∂(μM.prod μU).map e) = _
    rw [integral_map e.continuous.measurable.aemeasurable hF.aestronglyMeasurable, integral_prod _ hi]
    congr 1
    funext m
    change _ = (∫ u, δ (e (m,u)) * f (e (m,u)) ∂μU) * L (τ m v)
    rw [← integral_mul_const]
    congr 1
    funext u
    simp only [F, hact, he, map_smul, smul_eq_mul]
    ring
  have ht : Langlands.Character.distribution η ρ hρ f = Langlands.Character.distribution μM τ hτ ψ :=
    congrArg FiniteRankEnd.trace (Subtype.ext heq)
  have hi : (∫ p, δ p * f p ∂η) = ∫ m, ψ m ∂μM := by
    change (∫ p, w p ∂(μM.prod μU).map e) = _
    rw [integral_map e.continuous.measurable.aemeasurable w.continuous.aestronglyMeasurable]
    exact integral_prod _ (b.integrable (μM.prod μU))
  rw [trace_scale ν η _ (isMulLeftInvariant_eq_smul ν η) ρ hρ, ht, ha ψ hs, ← hi]
  conv_rhs => rw [isMulLeftInvariant_eq_smul ν η, integral_smul_nnreal_measure]
  rw [mul_left_comm]
  rfl

open TwistedLocalDescent

/-- A disjoint partition of the relevant part of the parabolic computes the trace
as a sum of orbital integrals. -/
theorem trace_windows (T : Triple G) (hp : Continuous T.projection)
    [LocallyCompactSpace T.M] [LocallyCompactSpace T.P]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure T.P) [ν.IsHaarMeasure]
    (κ : Measure K) [κ.IsHaarMeasure] (μM : Measure T.M) [μM.IsHaarMeasure]
    (hi : μ = (ν.prod κ).map (fun z => (z.1 : G) * z.2))
    {τ : Representation ℂ T.M V} (hτ : IsAdmissible τ)
    {ρ : Representation ℂ T.P V} (hρ : IsAdmissible ρ)
    (hπ : IsAdmissible (Induction.smoothInduced T.P ρ))
    (δ : T.P → ℝ) (hδ : IsLocallyConstant fun p => (δ p : ℂ))
    (hact : ∀ p v, ρ p v = (δ p : ℂ) • τ (T.projection p) v)
    {l : ℕ} (S : Fin l → Set T.M) (a : Fin l → ℂ)
    (ha : ∀ j, ∀ ψ : SchwartzBruhat T.M, Function.support ψ ⊆ S j →
      Langlands.Character.distribution μM τ hτ ψ = a j * ∫ m, ψ m ∂μM)
    (Q : Fin l → Set T.P) (ho : ∀ j, IsOpen (Q j))
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (f : SchwartzBruhat G)
    (hf : ∀ k : K, ∀ p : T.P, f ((k : G)⁻¹ * p * k) ≠ 0 →
      ∃ j, p ∈ Q j ∧ T.projection p ∈ S j) :
    Langlands.Character.distribution μ (Induction.smoothInduced T.P ρ) hπ f =
      ∑ j, a j * ∫ k : K, twistedOrbitalKernel (MonoidHom.id G) ν (Q j) δ f k ∂κ := by
  classical
  rw [trace_induced T.closed_P f hρ μ ν κ hπ hi]
  have hint (j : Fin l) : Integrable (fun k : K => a j *
      twistedOrbitalKernel (MonoidHom.id G) ν (Q j) δ f k) κ := by
    obtain ⟨J, -, -, hJ⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
    have hb := hJ f (Finset.mem_singleton_self f)
    have hc := continuous_twistedOrbitalKernel (MonoidHom.id G) continuous_id ν (Q j) δ f
      J.toSubgroup J.isOpen (fun v hv w hw g => by rw [hb.2 ⟨w,hw⟩, hb.1 ⟨v,hv⟩])
    exact ((hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  congr 1
  funext k
  let b := kernel T.closed_P f k k
  have hcut (j : Fin l) : (Q j).indicator (b : T.P → ℂ) ∈ schwartzBruhatSubmodule T.P := by
    apply indicator_mem_schwartzBruhat b (ho j) (T := ⋃ i, ⋃ (_ : i ≠ j), Q i)
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i)
    · simp only [Set.disjoint_iUnion_right]
      exact fun i h => hd j i (Ne.symm h)
    · intro p h
      obtain ⟨i,hi,-⟩ := hf k p h
      by_cases he : i = j
      · exact Or.inl (he ▸ hi)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,he,hi⟩)
  let t (j : Fin l) : SchwartzBruhat T.P := ⟨_, hcut j⟩
  have he : b = ∑ j, t j := by
    apply Subtype.ext
    funext p
    rw [Submodule.coe_sum, Finset.sum_apply]
    change b p = ∑ j, (Q j).indicator (b : T.P → ℂ) p
    by_cases hz : b p = 0
    · simp [Set.indicator, hz]
    obtain ⟨j,hj,-⟩ := hf k p hz
    rw [Finset.sum_eq_single j (fun i _ h => Set.indicator_of_notMem
      (Set.disjoint_left.mp (hd j i (Ne.symm h)) hj) _) (by simp), Set.indicator_of_mem hj]
  change Langlands.Character.distribution ν ρ hρ b = _
  rw [he, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs (p : T.P) (h : t j p ≠ 0) : T.projection p ∈ S j := by
    change (Q j).indicator (b : T.P → ℂ) p ≠ 0 at h
    by_cases hj : p ∈ Q j
    · rw [Set.indicator_of_mem hj] at h
      obtain ⟨i,hi,hS⟩ := hf k p h
      have he : i = j := Classical.byContradiction fun hn => Set.disjoint_left.mp (hd i j hn) hi hj
      exact he ▸ hS
    exact (h (Set.indicator_of_notMem hj _)).elim
  rw [trace_inflation T hp ν μM hτ hρ _ hδ hact _ _ (ha j) (t j) hs]
  unfold twistedOrbitalKernel
  congr 2
  funext p
  change (δ p : ℂ) * (Q j).indicator (b : T.P → ℂ) p = (Q j).indicator
    (fun p => (δ p : ℂ) * b p) p
  by_cases hj : p ∈ Q j <;> simp [hj]

end Langlands.KazhdanPatterson.CoverInduced
