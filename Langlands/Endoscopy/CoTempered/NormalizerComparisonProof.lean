import Langlands.Endoscopy.CoTempered.NormalizerComparison
import Langlands.Endoscopy.GenericIntertwining.WeylDecompositionProof
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace Langlands.Endoscopy.CoTempered.NormalizerComparison
open Filter _root_.Topology MeasureTheory
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

section Basic
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}

theorem sections_ext {σ : Representation ℂ D.M V} {f f' : D.sections σ}
    (h : ∀ x, D.eval σ f x = D.eval σ f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

theorem eq_of_dual {v w : V} (h : ∀ ω : Module.Dual ℂ V, ω v = ω w) : v = w := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ω => by rw [map_sub, h, sub_self]

/-- Identity theorem: a function meromorphic on a preconnected set `S`, vanishing near a
point of `S` and analytic at a point `s ∈ S`, vanishes at `s`. -/
theorem eq_zero_of_meromorphicOn {d : ℂ → ℂ} {S : Set ℂ} (hd : MeromorphicOn d S)
    (hS : IsPreconnected S) {a s : ℂ} (ha : a ∈ S) (hs : s ∈ S) (h0 : d =ᶠ[𝓝 a] 0)
    (han : AnalyticAt ℂ d s) : d s = 0 := by
  have htop : meromorphicOrderAt d a = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h0.filter_mono nhdsWithin_le_nhds)
  have hev : ∀ᶠ z in 𝓝[≠] s, d z = 0 :=
    meromorphicOrderAt_eq_top_iff.mp (hd.meromorphicOrderAt_eq_top_of_isPreconnected hS ha hs htop)
  exact tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hev))

end Basic

/-- `NormalizerComparisonStatement`: on the region `A` the Weyl decomposition and the
scalar identity give `e R = N`; the identity theorem along flat families carries the
equality of coefficients to every point of a punctured neighbourhood of `0` where they are
analytic. -/
theorem normalizerComparison : NormalizerComparisonStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D K ls ε hw π _ _ μ ν r rA e κ S A R F hM hπ hμ hN hF hsc he hNm hσ hreg
  -- On the region `A`.
  have hA : ∀ s ∈ A, ∀ f, e s • R s f =
      (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s) f := by
    intro s hs f
    obtain ⟨J, hJ, hRJ⟩ := hN.integral s hs
    obtain ⟨J', hJ', hFJ'⟩ := hF s hs
    have hdec := weylDecomposition (titsLift D ls ε hw) (titsLift D ls ε hw).pullback
      (titsLift D ls ε hw).transports_pullback (π s) hM (hπ s) μ ν hμ J J' hJ hJ'
    have h1 : J f = (titsLift D ls ε hw).transports_pullback.left (π s) 1 (J' f) := by
      rw [hdec]; rfl
    change e s • R s f = (titsLift D ls ε hw).transports_pullback.left (π s) (κ s)
      (F s D.toLevi (titsLift D ls ε hw).pullback f)
    rw [hRJ, h1, hFJ']
    simp only [Lift.Transports.left, one_smul, smul_smul]
    rw [hsc s hs]
    refine (smul_smul _ _ _).symm.trans ?_
    exact congrArg (κ s • ·) (map_smul _ _ _).symm
  -- Equality of coefficients at analytic points of `S`.
  have hcoef : ∀ Φ, Flat D K π Φ → ∀ g ω, ∀ s ∈ S, AnalyticAt ℂ (coeff R Φ g ω) s →
      AnalyticAt ℂ (coeff (fun s => (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s))
        Φ g ω) s →
      e s * coeff R Φ g ω s =
        coeff (fun s => (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)) Φ g ω s := by
    intro Φ hΦ g ω s hsS h1 h2
    obtain ⟨a, ha⟩ := hN.nonempty
    have hd := eq_zero_of_meromorphicOn
      (d := fun z => e z * coeff R Φ g ω z -
        coeff (fun s => (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)) Φ g ω z)
      (fun z hz => ((he z hz).meromorphicAt.mul (hN.meromorphicOn Φ hΦ g ω z hz)).sub
        (hNm Φ hΦ g ω z hz))
      hN.connected (hN.region ha) hsS
      (by
        filter_upwards [hN.openRegion.mem_nhds ha] with z hz
        show e z * ω (D.eval _ (R z (Φ z)) g) -
          ω (D.eval _ ((titsLift D ls ε hw).normalizedOperator (π z) (F z) (κ z) (Φ z)) g) = 0
        rw [← hA z hz (Φ z)]
        change e z * ω (D.eval _ (R z (Φ z)) g) - ω (e z • D.eval _ (R z (Φ z)) g) = 0
        rw [map_smul, smul_eq_mul, sub_self])
      (((he s hsS).mul h1).sub h2)
    exact sub_eq_zero.mp hd
  -- The punctured neighbourhood.
  have hS0 : S \ {0} ∈ 𝓝[≠] (0 : ℂ) := sdiff_mem_nhdsWithin_compl (hN.openSet.mem_nhds hN.zero) _
  filter_upwards [hreg, hS0] with s hs hsS f
  obtain ⟨Φ, hΦ, rfl⟩ := hσ s f
  apply sections_ext
  intro x
  apply eq_of_dual
  intro ω
  have := hcoef Φ hΦ x ω s hsS.1 (hs Φ hΦ x ω).1 (hs Φ hΦ x ω).2
  change ω (e s • D.eval _ (R s (Φ s)) x) = _
  rw [map_smul, smul_eq_mul]
  exact this

end Langlands.Endoscopy.CoTempered.NormalizerComparison
