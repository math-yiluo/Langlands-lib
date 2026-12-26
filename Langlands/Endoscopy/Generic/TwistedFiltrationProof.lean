import Langlands.Endoscopy.Generic.TwistedFiltration
import Langlands.Endoscopy.Generic.WhittakerPushProof
import Langlands.Endoscopy.Generic.CompactStabilityProof
import Langlands.Endoscopy.Generic.TwistedIsolationProof

/-! # A simultaneous choice of twisted compact tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped Pointwise _root_.Topology Asymptotics
universe g h w o k
namespace TwistedFiltration

private theorem choosePairs {X : Type*} {R : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ p, R n p) : ∃ p : ℕ → X, ∀ᶠ n in atTop, R n (p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose p hp using fun n => hN (max N n) (le_max_left _ _)
  refine ⟨p, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [max_eq_right hn] using hp n

private theorem nested {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} (C : ℕ → CompactType μ) (U Q : Subgroup G)
    (h : ∀ᶠ n in atTop, (C n).Nested (C (n+1)) U Q) :
    ∀ᶠ n in atTop, ∀ m ≥ n, (C n).Nested (C m) U Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with n hn m hm
  induction hm with
  | refl => exact ⟨fun _ => id, fun _ => id⟩
  | @step m hle ih =>
    have hs := hN m (hn.trans hle)
    exact ⟨fun y => (hs.1 y) ∘ (ih.1 y), fun y => (ih.2 y) ∘ (hs.2 y)⟩

end TwistedFiltration

open TwistedFiltration in
set_option maxHeartbeats 2200000 in
theorem twistedFiltration : TwistedFiltrationStatement.{g,h,w,o,k} := by
  intro F _ _ _ _ _ X Y T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ _ θ ι V P e f A B Z t d N _ ρ W U Q χ K
    u ψ _ β hs hn dT O _ Γ r₀ z hβ L D m δ r
    hpush hfib hv hθ hθθ hi hι he hθe hf hfe ha ha' hb hb' hz hz' ht hd hw hO' hO
    hu hq hχ hθu hθq hcont hopen hconj htarget hint hreg hlow hsr hsl hpatch hpos hneg hlevels
  have hpaired := whittakerPush μ ν θ ι V P e f A B Z t d ρ W U Q χ
    hpush hfib hv hθ hθθ hi hι he hθe hf hfe ha ha' hb hb' hz hz' ht hd hw hO' hO hu hq hχ hθu hθq
  let Z' n := scaledSubgroup Z (t n)
  have htypes : ∀ᶠ n in atTop, ∃ p : CompactType μ × CompactType ν,
      p.1.K = K n ∧ p.1.Factored U χ Q ∧ p.1.Invariant θ ∧
      (∀ y : U, y.val ∈ K (n+1) → p.1.Intertwines y.val → y.val ∈ p.1.K) ∧
      CommonPhase.{h,0,0} f (Z' n) p.2.f (fun v => (dT.measure.real (Z' n : Set T) : ℂ)⁻¹ *
        pairingCharacter ψ β (-((t n ^ 2)⁻¹ • z)) v) ∧
      0 < r ∧ ∃ (v : SchwartzBruhat G) (a : G), (r : ℂ) * Distribution.ofMeasure μ v = 1 ∧
        P v p.2.f = Hecke.TestFunction.pullback (twistedTranslation θ a) p.1.f := by
    filter_upwards [hpaired, hlevels] with n hp hl
    obtain ⟨_, _, a, M, R, I, b, α, q, U', Q', χ', K', M', R', I', b', hfix, hcoord,
      hker, hx, hy, hqB, hqR, hqU, hnext, hu', hq', hχ', hcoord', hcomp, hop, hvol⟩ := hl
    obtain ⟨C, c, heq, _, hfact, hinv, hdetect, hphase, hr, v, hmass, htest⟩ :=
      hp a (K n) M R I b α q U' Q' χ' K' M' R' I' b' (inversePhase ψ β z (t n))
        hfix hcoord hker hx hy hqB hqR hqU hu' hq' hχ' hcoord' hcomp hop
    refine ⟨(C,c), heq, hfact, hinv, ?_, ?_, hr, v, a, hmass, htest⟩
    · intro y hy hi
      obtain ⟨w, hw, hwq, hwy⟩ := hnext y hy
      rw [hwy] at hi ⊢
      exact hdetect w hw hwq hi
    · rw [hvol] at hphase
      exact hphase
  obtain ⟨p, hp⟩ := choosePairs htypes
  let C := fun n => (p n).1
  let c := fun n => (p n).2
  have hK : ∀ᶠ n in atTop, (C n).K = K n := hp.mono fun _ h => h.1
  have hsucc : ∀ᶠ n in atTop, (C (n+1)).K = K (n+1) := (tendsto_add_atTop_nat 1).eventually hK
  have hadj : ∀ᶠ n in atTop, (C n).Nested (C (n+1)) U Q := by
    filter_upwards [hK, hsucc, hlevels] with n h h' hl
    unfold CompactType.Nested
    rw [h, h']
    exact ⟨hl.1, hl.2.1⟩
  obtain ⟨happ, hstable, _⟩ := compactStability μ C U χ Q
    (fun y => (hK.and (hpos y)).mono fun n h => by rw [h.1]; exact h.2)
    (fun J => (hK.and (hneg J)).mono fun n h => by rw [h.1]; exact h.2)
    (by
      filter_upwards [hp, hsucc, nested C U Q hadj] with n h h' hnest
      refine ⟨h.2.1, hnest, ?_⟩
      rw [h']
      exact h.2.2.2.1)
  obtain ⟨_, hgood⟩ := hp.exists
  refine ⟨C, hK, happ, hstable, hp.mono fun _ h => h.2.2.1, hgood.2.2.2.2.2.1, ?_⟩
  exact twistedIsolation.{g,h,0,0,o,k,0} μ ν θ ι V P u C c r ψ hs hn dT f Γ r₀ z Z t
    hθ hcont hι hopen hconj hpush hint hf htarget hreg hlow hsr hsl hz' hz ht hpatch
    (hp.mono fun _ h => h.2.2.2.2.1) (hp.mono fun _ h => h.2.2.2.2.2.2)

end Langlands.Endoscopy.Generic
