import Langlands.Endoscopy.LieTrace.OrbitalEscape

/-! # Separation of escaping centers by a continuous invariant -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Filter Set MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology
universe u

private lemma separate_compact {F V : Type*} [Field F] [TopologicalSpace F] [T2Space F]
    [AddCommGroup V] [Module F V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul F V]
    {B K : Set V} (hB : IsCompact B) (hK : IsCompact K) {p : V → F} (hp : Continuous p)
    {z : V} (hz : p z ≠ p 0) :
    ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ w ∈ U, ∀ b ∈ B, ∀ k ∈ K, p (w + a • b) ≠ p (a • k) := by
  let T : Set ((V × F) × (V × V)) := {q | p (q.1.1 + q.1.2 • q.2.1) ≠ p (q.1.2 • q.2.2)}
  have ho : IsOpen T := (isClosed_eq
    (hp.comp (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd.fst)))
    (hp.comp (continuous_fst.snd.smul continuous_snd.snd))).isOpen_compl
  have hsub : {(z, (0 : F))} ×ˢ (B ×ˢ K) ⊆ T := by
    rintro ⟨w, b, k⟩ ⟨hw, _⟩
    obtain rfl : w = (z, (0 : F)) := hw
    change p (z + (0 : F) • b) ≠ p ((0 : F) • k)
    simpa only [zero_smul, add_zero] using hz
  obtain ⟨P, Q, hP, _, hp', hq, hpq⟩ := generalized_tube_lemma isCompact_singleton (hB.prod hK) ho hsub
  obtain ⟨U, hu, S, hs, hus⟩ := mem_nhds_prod_iff.mp (hP.mem_nhds (hp' (mem_singleton _)))
  refine ⟨U, hu, ?_⟩
  filter_upwards [hs] with a ha w hw b hb k hk
  exact hpq (show ((w,a),(b,k)) ∈ P ×ˢ Q from ⟨hus ⟨hw, ha⟩, hq ⟨hb, hk⟩⟩)

theorem orbitalEscape : OrbitalEscapeStatement.{u} := by
  classical
  intro F _ _ _ _ G _ _ ψ P C hc z hz B hB
  obtain ⟨K, hK, hk⟩ := hc
  unfold NullDirection at hz
  push Not at hz
  obtain ⟨p, hp, hinv, hne⟩ := hz
  obtain ⟨U, hu, hsep⟩ := separate_compact hB hK hp hne
  refine ⟨U, hu, ?_⟩
  filter_upwards [hsep] with a ha x hx f hf y hy
  obtain ⟨g, hg⟩ := hk y hy
  have hact (h : rationalPoints G) : p (a • (h • y)) = p (a • y) := by
    have he : h • (a • y) = a • (h • y) := map_smul (conjugation G h) a y
    rw [← he, hinv]
  have htest (h : rationalPoints G) : f.val (h • y) = 0 := by
    by_contra hne'
    obtain ⟨b, hb, heq⟩ := hf (show h • y ∈ Function.support f.val from hne')
    apply ha _ hx _ hb _ hg
    change x + b = h • y at heq
    rw [← smul_add, heq, hact, hact]
  unfold Kernel.J
  split
  · have hzero : ActionOrbital.orbitFunction (rationalPoints G) y f.val = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ h => exact htest h⁻¹
    unfold ActionOrbital.orbitalIntegral
    rw [hzero, integral_zero, mul_zero]
  · rfl

end Langlands.Endoscopy.LieTrace
