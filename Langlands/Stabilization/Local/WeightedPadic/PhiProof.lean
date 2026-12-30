import Langlands.Stabilization.Local.WeightedPadic.Phi
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # Construction of the weighted character map in p-adic height charts -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart
open Langlands.Stabilization.Local.Spectral hiding point

universe u v w t r s

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {σ : Measure (RealTorus Λ)} [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]

open Schwartz.TorusCoordinates HarmonicAnalysis.TorusFourier in
/-- Fourier uniqueness for continuous functions in the height coordinates. -/
theorem eq_zero_of_heightCoefficient_eq_zero (hΛ : FullLattice Λ)
    {T : RealTorus Λ → ℂ} (hc : Continuous T) (hz : ∀ X, heightCoefficient σ T X = 0) :
    T = 0 := by
  obtain ⟨n, b, hb⟩ := hΛ
  have := isProbabilityMeasure_circleMeasure hb σ
  have : (circleMeasure hb σ).IsOpenPosMeasure :=
    (torusHomeo hb).continuous.isOpenPosMeasure_map (torusHomeo hb).surjective
  have he : (fun w => T (fromCircle b w)) = 0 := by
    apply eq_zero_of_torusFourierCoeff_eq_zero (circleMeasure hb σ) (hc.comp (continuous_fromCircle hb))
    intro m
    have h := torusCoefficient_eq hb σ T (-m)
    rw [neg_neg] at h
    refine h.symm.trans ?_
    simpa only [Schwartz.torusCoefficient, heightCoefficient, mul_comm] using hz (latticeEquiv hb (-m))
  funext μ
  simpa only [fromCircle_toCircle hb, Pi.zero_apply] using congrFun he (toCircle b μ)

omit [IsProbabilityMeasure σ] in
/-- Continuity in the imaginary parameter makes every phased integrand integrable. -/
private theorem coefficient_linear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hΛ : FullLattice Λ) (T : RealTorus Λ → V →ₗ[ℂ] ℂ)
    (hc : ∀ f, Continuous fun μ => T μ f) (X : Λ) :
    IsLinearMap ℂ (fun f => heightCoefficient σ (fun μ => T μ f) X) := by
  have := hΛ.compact
  have hi (f : V) : Integrable (fun μ => phase (-X) μ * T μ f) σ :=
    ((phase_continuous (-X)).mul (hc f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · intro f g
    simp only [heightCoefficient, map_add, mul_add]
    exact integral_add (hi f) (hi g)
  intro c f
  simp only [heightCoefficient, map_smul, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- A compact cutoff equal to one on the specified height preserves the whole slice. -/
private theorem compactCut_eq_slice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type*} [AddCommGroup A] {C : HeightChart G A} {a : A} {b : A → ℂ}
    {f : C.ac} {g : SchwartzBruhat G} (hb : b a = 1) (hg : g.val = C.cut b f.val) :
    C.compactCut (point a) g = C.slice a f := by
  apply Subtype.ext
  change C.cut (point a) g.val = C.cut (point a) f.val
  rw [hg, C.cut_point, hb, one_smul]

namespace WeightedSpectrum

variable {M : Type u} [Group M] [TopologicalSpace M] {D : HeightChart M Λ} {ι : Type w}
    {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G] {I : Type s}
    {S : WeightedSpectrum O G I}

/-- All Fourier coefficients together separate compact orbital classes. -/
theorem compact_ext (hΛ : FullLattice Λ) (ht : S.TraceSeparates) {x y : O.compact.Q}
    (h : ∀ i X, S.traceCoefficient σ i X x = S.traceCoefficient σ i X y) : x = y := by
  apply sub_eq_zero.mp
  apply ht.2
  intro i μ
  have hz (X : Λ) : S.traceCoefficient σ i X (x - y) = 0 := by
    exact ((coefficient_linear (σ := σ) hΛ (S.trace i) (ht.1 i) X).map_sub x y).trans
      (sub_eq_zero.mpr (h i X))
  exact congrFun (eq_zero_of_heightCoefficient_eq_zero hΛ (ht.1 i (x - y)) hz) μ

omit [IsProbabilityMeasure σ] in
theorem almostWeighted_linear [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {A : Type r} [AddCommGroup A]
    (hΛ : FullLattice Λ) (hc : S.WeightedContinuous)
    (C : HeightChart G A) (p : Λ → A) (i : I) (X : Λ) :
    IsLinearMap ℂ (S.almostWeightedCoefficient σ C p i X) :=
  coefficient_linear hΛ (fun μ => (S.weighted i μ).comp (C.slice (p X)))
    (fun f => hc i (C.slice (p X) f)) X

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M]

omit [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] in
/-- Only the coefficient at `X` can be nonzero on the compact component at `X`. -/
theorem trace_component (hs : S.TraceSupport σ) (i : I) (X Y : Λ) (x : O.almost.Q) :
    S.traceCoefficient σ i Y (O.component X x) =
      point X Y * S.almostTraceCoefficient σ i Y x := by
  by_cases e : Y = X
  · subst Y
    simp [point, almostTraceCoefficient]
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective x
  have he : D.compactCut (point X) (D.slice X f) = D.slice X f :=
    compactCut_eq_slice (b := point X) (by simp [point]) rfl
  change S.traceCoefficient σ i Y (O.compact.classOf (D.slice X f)) = _
  rw [← he, hs]
  simp [point, e]

/-- At a given orbital index it suffices to compare traces at its own height. -/
theorem eval_eq_of_trace_eq (hΛ : FullLattice Λ) (hs : S.TraceSupport σ)
    (ht : S.TraceSeparates) (j : ι) {x y : O.almost.Q}
    (h : ∀ i, S.almostTraceCoefficient σ i (O.ht j) x = S.almostTraceCoefficient σ i (O.ht j) y) :
    O.almost.eval j x = O.almost.eval j y := by
  have he : O.component (O.ht j) x = O.component (O.ht j) y := by
    apply compact_ext hΛ ht (σ := σ)
    intro i X
    rw [trace_component hs, trace_component hs]
    by_cases e : X = O.ht j
    · rw [e, h]
    simp [point, e]
  simpa [O.eval_component, point] using congrArg (O.compact.eval j) he

theorem almost_ext (hΛ : FullLattice Λ) (hs : S.TraceSupport σ) (ht : S.TraceSeparates)
    {x y : O.almost.Q}
    (h : ∀ i X, S.almostTraceCoefficient σ i X x = S.almostTraceCoefficient σ i X y) : x = y :=
  (orbitalQuotient O.almost).2 _ _ fun j => eval_eq_of_trace_eq hΛ hs ht j (fun i => h i _)

omit [IsProbabilityMeasure σ] in
theorem almostTrace_linear (hΛ : FullLattice Λ) (ht : S.TraceSeparates) (i : I) (X : Λ) :
    IsLinearMap ℂ (S.almostTraceCoefficient σ i X) :=
  coefficient_linear hΛ (fun μ => (S.trace i μ).comp (O.component X))
    (fun x => ht.1 i (O.component X x)) X

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {A : Type r} [AddCommGroup A]

omit [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] in
/-- Singleton realizations at a common level glue to one almost compact representative.
The subgroup in the conclusion depends only on the input subgroup. -/
theorem realize_at_level (hs : S.TraceSupport σ) (hr : S.LocalizedRealization σ)
    (C : HeightChart G A) (p : Λ → A) (K : CompactOpenSubgroup G) :
    ∃ L : CompactOpenSubgroup M, ∀ f : C.ac, IsBiInvariant K.toSubgroup f.val →
      ∃ g : D.ac, IsBiInvariant L.toSubgroup g.val ∧
        ∀ i X, S.almostTraceCoefficient σ i X (O.almost.classOf g) =
          S.almostWeightedCoefficient σ C p i X f := by
  let K' : CompactOpenSubgroup G := ⟨K.1 ⊓ C.kernel, K.2.inter_right C.kernel.isClosed⟩
  obtain ⟨L, hL⟩ := hr K'
  let L' : CompactOpenSubgroup M := ⟨L.1 ⊓ D.kernel, L.2.inter_right D.kernel.isClosed⟩
  refine ⟨L', fun f hf => ?_⟩
  have hi (a : A) : IsBiInvariant K'.toSubgroup (C.slice a f) := by
    intro k hk l hl g
    rw [slice_apply, C.height_bi hk.2 hl.2, hf k hk.1 l hl.1, slice_apply]
  have hp (X : Λ) : (Function.support (point X)).Finite := by
    apply (Set.finite_singleton X).subset
    intro Y hy
    by_contra e
    exact hy (ite_eq_right e)
  choose F hF he using fun X : Λ => hL (C.slice (p X) f) (hi (p X)) (point X) (hp X)
  obtain ⟨g, hg, -⟩ := D.glue F ⟨L, hF⟩
  refine ⟨g, ?_, ?_⟩
  · have hg' (m : M) : g.val m = F (D.height m) m := by
      simpa [point] using congrArg (fun φ : SchwartzBruhat M => φ m) (hg (D.height m))
    intro k hk l hl m
    rw [hg', D.height_bi hk.2 hl.2, hF _ k hk.1 l hl.1, hg']
  intro i X
  change S.traceCoefficient σ i X (O.compact.classOf (D.slice X g)) = _
  rw [hg, hs, he]
  simp [point, almostWeightedCoefficient]

/-- Choose representing classes pointwise. Separation forces these choices to be linear. -/
theorem existsUnique_represents (hΛ : FullLattice Λ) (hs : S.TraceSupport σ)
    (ht : S.TraceSeparates) (hc : S.WeightedContinuous) (hr : S.LocalizedRealization σ)
    (C : HeightChart G A) (p : Λ → A) : ∃! Φ, S.Represents σ C p Φ := by
  have hex (f : C.ac) : ∃ x : O.almost.Q, ∀ i X, S.almostTraceCoefficient σ i X x =
      S.almostWeightedCoefficient σ C p i X f := by
    obtain ⟨K, hf⟩ := f.property.1
    obtain ⟨_, hL⟩ := realize_at_level hs hr C p K
    obtain ⟨g, _, hg⟩ := hL f hf
    exact ⟨O.almost.classOf g, hg⟩
  choose F hF using hex
  have hlin : IsLinearMap ℂ F := by
    constructor
    · intro f g
      apply almost_ext hΛ hs ht
      intro i X
      rw [(almostTrace_linear (σ := σ) hΛ ht i X).map_add, hF, hF, hF,
        (almostWeighted_linear (σ := σ) hΛ hc C p i X).map_add]
    intro c f
    apply almost_ext hΛ hs ht
    intro i X
    rw [(almostTrace_linear (σ := σ) hΛ ht i X).map_smul, hF, hF,
      (almostWeighted_linear (σ := σ) hΛ hc C p i X).map_smul]
  refine ⟨hlin.mk' F, hF, ?_⟩
  intro Ψ hΨ
  apply LinearMap.ext
  intro f
  exact almost_ext hΛ hs ht fun i X => (hΨ f i X).trans (hF f i X).symm

end WeightedSpectrum

open WeightedSpectrum in
/-- The representing map, its orbital values and uniform representatives, and the two
cutoff rules in p-adic height charts. -/
theorem weightedCharacterPhiStatement : WeightedCharacterPhiStatement.{u,v,w,t,r,s} := by
  intro M _ _ _ _ _ _ E _ _ Λ D ι O G _ _ _ _ _ _ A _ C p I S σ _ _ hΛ hs ht hc hw hr
  refine ⟨existsUnique_represents hΛ hs ht hc hr C p, ?_⟩
  intro h Φ
  have hΦ : S.Represents σ C p Φ := h.exists.choose_spec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f b g hg j
    rw [← smul_eq_mul, ← map_smul]
    apply eval_eq_of_trace_eq hΛ hs ht
    intro i
    rw [(almostTrace_linear (σ := σ) hΛ ht i _).map_smul, hΦ, hΦ]
    have he (a : A) : C.slice a g = b a • C.slice a f := by
      apply Subtype.ext
      change C.cut (point a) g.val = b a • C.cut (point a) f.val
      rw [hg, C.cut_point]
    unfold almostWeightedCoefficient
    rw [he]
    exact (coefficient_linear (σ := σ) hΛ (S.weighted i) (hc i) (O.ht j)).map_smul _ _
  · intro K
    obtain ⟨L, hL⟩ := realize_at_level hs hr C p K
    refine ⟨L, fun f hf => ?_⟩
    obtain ⟨g, hi, he⟩ := hL f hf
    exact ⟨g, hi, almost_ext hΛ hs ht fun i X => (he i X).trans (hΦ f i X).symm⟩
  · intro f b φ hφ j
    rw [← O.eval_ofCompact, ← smul_eq_mul, ← map_smul]
    apply eval_eq_of_trace_eq hΛ hs ht
    intro i
    rw [(almostTrace_linear (σ := σ) hΛ ht i _).map_smul, hΦ]
    change S.traceCoefficient σ i (O.ht j)
      (O.compact.classOf (D.compactCut (point (O.ht j)) φ)) = _
    rw [hs, hφ, almostWeightedCoefficient, slice_includeTest, hw]
    simp [point, mul_comm]
  · intro j b f g hb hg
    have he := congrArg (O.value j) (compactCut_eq_slice hb hg)
    rw [O.atHeight] at he
    simpa [point] using he
  intro i X b f g hb hg
  have he := congrArg (S.weightedCoefficient σ i X) (compactCut_eq_slice hb hg)
  rw [hw] at he
  simpa [point, almostWeightedCoefficient] using he

end Langlands.Stabilization.Local.WeightedPadic
