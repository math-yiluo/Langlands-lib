import Langlands.Endoscopy.GenericIntertwining.DiagonalFiber
import Langlands.Endoscopy.GenericIntertwining.DualWallWord

/-! # Opposite approaches to zero for a pair of rank-one calculations -/

noncomputable section
open MeasureTheory Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

namespace ShahidiStep

/-- Approach zero with the local parameter positive real. -/
def ray (c : ℂ) : Filter ℂ := Filter.map (fun t : ℝ => (t : ℂ) / c) (𝓝[>] 0)

instance (c : ℂ) : (ray c).NeBot := by unfold ray; infer_instance

variable {c : ℂ} {κ : Type*}

theorem ray_le (hc : c ≠ 0) : ray c ≤ 𝓝[≠] (0 : ℂ) := by
  change Tendsto (fun t : ℝ => (t : ℂ) / c) (𝓝[>] 0) (𝓝[≠] (0 : ℂ))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (fun t : ℝ => (t : ℂ) / c) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hc

/-- Both grades of a multipliable root are in the open strip. -/
def InStrip (a : ShahidiStep κ) (t : ℂ) : Prop :=
  0 < (a.multiple.val * t).re ∧ (a.multiple.val * t).re < 1 / 2

theorem strip (hc : c ≠ 0) (a : ShahidiStep κ) :
    ∀ᶠ z in ray c, a.InStrip (c * z) := by
  have hp : (0 : ℝ) < a.multiple.val := by exact_mod_cast a.multiple.property
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 : ℝ) / 2 / a.multiple.val := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact gt_mem_nhds (by positivity)
  rw [ray, eventually_map]
  filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
  rw [InStrip, mul_div_cancel₀ _ hc, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact ⟨mul_pos hp ht, (mul_comm _ _).trans_lt ((lt_div_iff₀ hp).mp ht')⟩

theorem strips (hc : c ≠ 0) (l : List (ShahidiStep κ)) :
    ∀ᶠ z in ray c, ∀ a ∈ l, a.InStrip (c * z) :=
  (eventually_all_finite l.finite_toSet).mpr fun a _ => strip hc a

end ShahidiStep

open HarmonicAnalysis Langlands.LocalFactor CommonClosure CommonClosureSpectral
open Langlands.LocalFactor.NonabelianSystem

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D P : Parabolic G} {w : Lift D P} {K : Subgroup G}

namespace InversionField

variable {e : ReciprocityFamily F} {ε : Assignment.{u,u} F}
    {ψ : AdditiveCharacter F E} {μ : SelfDualMeasure F E ψ}
    {ν : ∀ B : InversionField F E, SelfDualMeasure F B.val
      (traceCharacter F E B.val B.property ψ)}
    {a : ShahidiStep (InversionField F E)} {c : ℂ}
    {τ : ℂ → Representation ℂ D.M V} {y : w.JacquetLine K τ}
    [MeasurableSpace w.domain] [BorelSpace w.domain] {ξ : Measure w.domain}

/-- Fixed data on the line. No choice of a point in the strip is needed. -/
def DiagonalStep (e : ReciprocityFamily F) (ε : Assignment.{u,u} F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (ν : ∀ B : InversionField F E, SelfDualMeasure F B.val
      (traceCharacter F E B.val B.property ψ))
    (a : ShahidiStep (InversionField F E)) (c : ℂ)
    (y : w.JacquetLine K τ) (ξ : Measure w.domain) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (π₀ : Representation ℂ D.M V)
    (L : D.M →* Multiplicative (I → ℤ)) (q : ℝ) (d : I → ℂ) (B : InversionField F E),
    y.FullLine ξ π₀ L q d ∧
    (FullSplit F E e ε ψ μ ν B a c y π₀ L q d ∨
      ∃ (C : InversionField F E) (h : B.val.field ≤ C.val.field),
        FullUnitary F E e ε ψ μ ν B C h a c y π₀ L q d)

theorem DiagonalStep.fibers (r : DiagonalStep e ε ψ μ ν a c y ξ) (hc : c ≠ 0) :
    ∀ᶠ z in ShahidiStep.ray c,
      CellFiber F E e ε ψ μ ν w K ξ a (c * z) (τ z) (y.Ω z).val (y.Ωw z).val := by
  obtain ⟨I, i, π₀, L, q, d, B, b, hr⟩ := r
  have hS : ∀ᶠ z in ShahidiStep.ray c, z ∈ y.S :=
    (ShahidiStep.ray_le hc).trans nhdsWithin_le_nhds (y.source.openSet.mem_nhds y.source.zero)
  filter_upwards [hS, ShahidiStep.strip hc a] with z hz hs
  exact fiber_of_diagonal b hz hs.1 hs.2 hr

/-- Only the integral at the identity needs to be checked along this ray. -/
theorem DiagonalStep.coefficient (r : DiagonalStep e ε ψ μ ν a c y ξ)
    (hc : c ≠ 0) (hε : IsSystem F e ε) (hw : w.rep ∈ K)
    {J : ∀ z, (D.ind (τ z)).IntertwiningMap (P.ind (w.act (τ z)))}
    (hj : ∃ᶠ z in ShahidiStep.ray c, ∀ f,
      HasWeylIntegral (τ z) D.N P.N w.rep ξ (D.eval _ f) 1 (P.eval _ (J z f) 1)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f,
      a.coefficient (conjugate F E e ε hε ψ μ ν) (c * z) *
        (y.Ωw z).val (J z f) = (y.Ω z).val f := by
  refine ((hj.and_eventually (r.fibers hc)).mono ?_).filter_mono (ShahidiStep.ray_le hc)
  rintro z ⟨hz, h⟩
  exact h.coefficient hε hw (w.realizes_of_one hz)

end InversionField

namespace PairAssembly.WeylWeights.WallWord
open ClassicalTits ClassicalWeight InversionProduct SignedPermutation ClassicalTable
open ArthurNormalization
open scoped Classical

variable {m : ℕ} {x : PairAssembly.{u,u} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}
    {b : W.WallWord Q R 0}

/-- The two words may use opposite sides of the origin. The strip
condition on every leaf follows from positivity of the step multiples. -/
def DualWord.testsOfRays (r : b.DualWord 0) (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    {S : Set ℂ} (hS : S ∈ 𝓝 (0 : ℂ)) (cs : IsPreconnected S)
    (hu : ∀ z ∈ S, Q.AnalyticTestAt K π u z) (hv : ∀ z ∈ S, R.AnalyticTestAt K π v z)
    (hf : ∃ᶠ z in ShahidiStep.ray b.slope, (∀ i ∈ b.steps, i.InStrip (b.slope * z)) →
      ∃ a : W.WallChart Q R (π z) (u z) (v z),
        InversionField.CellReduction F E x.e x.ε x.ψ x.μ x.ν a.χ (b.slope * z)
          (a.c.shifted a.e) (a.shifted (J z)) b.steps)
    (hr : ∃ᶠ z in ShahidiStep.ray (-b.slope), (∀ i ∈ r.steps, i.InStrip (-b.slope * z)) →
      ∃ a : W.WallChart Q R (π z) (u z) (v z),
        InversionField.CellReduction F E x.e x.ε x.ψ x.μ x.ν a.χ (-b.slope * z)
          a.returnLift (a.returning (J z)) r.steps)
    (hn : ∃ f, u 0 f ≠ 0)
    (hg : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
      (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible) :
    W.GammaTests K π J Q R := by
  refine r.tests h hd (mem_of_mem_nhds hS) (mem_of_mem_nhds hS) hS hS cs cs
    (by simpa using hu) (by simpa using hv) ?_ ?_ hn hg
  · refine ((hf.and_eventually (ShahidiStep.strips b.regular b.steps)).mono ?_).filter_mono
      (ShahidiStep.ray_le b.regular)
    rintro z ⟨hz, hs⟩
    obtain ⟨a, ha⟩ := hz hs
    exact ⟨a, ha.reduces x.system⟩
  · have hc := neg_ne_zero.mpr b.regular
    refine ((hr.and_eventually (ShahidiStep.strips hc r.steps)).mono ?_).filter_mono
      (ShahidiStep.ray_le hc)
    rintro z ⟨hz, hs⟩
    obtain ⟨a, ha⟩ := hz hs
    exact ⟨a, ha.reduces x.system⟩

end PairAssembly.WeylWeights.WallWord

end Langlands.Endoscopy.GenericIntertwining
