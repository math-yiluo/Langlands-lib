import Langlands.Endoscopy.Generic.TwistedIsolation
import Langlands.Endoscopy.Generic.TwistedPushProof
import Langlands.Endoscopy.Tempered.OrbitCellProof
import Langlands.Endoscopy.Tempered.LatticeTestProof

/-! # Isolation by Fourier transform on the fixed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped _root_.Topology Classical

universe g h f x o k r

theorem chartTransport_eq {X : Type x} [TopologicalSpace X] {H : Type h} [TopologicalSpace H]
    {e : OpenPartialHomeomorph X H} {φ : SchwartzBruhat X} {b : SchwartzBruhat H}
    (hb : InChart e φ b) : chartTransport e φ = b := by
  have he : ∃ w, InChart e φ w := ⟨b, hb⟩
  rw [chartTransport, dite_eq_left he]
  ext m
  by_cases hm : m ∈ e.target
  · rw [← e.right_inv hm, he.choose_spec.2.2 _ (e.map_target hm), hb.2.2 _ (e.map_target hm)]
  · exact (not_ne_iff.mp (mt (@he.choose_spec.2.1 m) hm)).trans
      (not_ne_iff.mp (mt (@hb.2.1 m) hm)).symm

theorem twistedIsolation : TwistedIsolationStatement.{g,h,f,x,o,k,r} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ _ θ ι V P u C c d F _ _ _ _ ψ
    X _ _ _ _ _ _ _ _ β hs hn dX e O _ B r₀ z L t
    hB hθ hi hfix hv hconj hp hu he _ hreg hlow hsr hsl ho hc ht hpatch hphase hpush U hU
  have := IsModuleTopology.isTopologicalAddGroup F X
  have := t2Space_of_finiteDimensional F X
  obtain ⟨hsmall, hone, hzero⟩ := orbitCell ψ hs hn H z (B.regular r₀) B.dim L t
    ho hc ht (hreg r₀) hpatch
  let S (n : ℕ) := dualCell hB (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • z)
  have hother : ∀ᶠ n in atTop, ∀ b : {r : O // r ≠ r₀}, ∀ φ : SchwartzBruhat X,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → B.regular b.val φ = 0 :=
    eventually_all.mpr fun b => hzero _ _ (hreg b.val) (hsr _ b.property)
  have hlower : ∀ᶠ n in atTop, ∀ j, ∀ φ : SchwartzBruhat X,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → B.lower j φ = 0 :=
    eventually_all.mpr fun j => hzero _ _ (hlow j) (hsl j)
  filter_upwards [hsmall _ (inter_mem hU (e.open_source.mem_nhds he)), hphase, hpush,
    hone, hother, hlower] with n hsub hph hpu h1 h2 h3
  obtain ⟨hopen, hcomp, hsub⟩ := hsub
  have hsrc := hsub.trans Set.inter_subset_right
  obtain ⟨φ, b, hφ, hb, hbe, hft, heq⟩ := latticeTest.{h,x,r} dX.measure hB e
    (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • z) (c n).f hopen hcomp hsrc hph
  have hchart : InChart e φ b := by
    refine ⟨hφ.trans hsrc, ?_, hbe⟩
    intro m hm
    obtain ⟨y, hy, rfl⟩ := hb hm
    exact e.map_source (hsrc hy)
  have hf : ∀ y, pairingFourierSB ψ hs hn dX φ y = ActionOrbital.unitTest (S n) y := hft
  refine ⟨φ, hφ.trans (hsub.trans Set.inter_subset_left), ?_, h1 _ hf,
    fun s h => h2 ⟨s, h⟩ _ hf, fun j => h3 j _ hf⟩
  obtain ⟨v, a, hd, hpa⟩ := hpu
  rw [tensorLift, chartTransport_eq hchart]
  exact twistedPush μ ν θ ι V P hθ hi hfix hv hconj hp u v b (c n).f a (C n).f d hu hd hpa heq

end Langlands.Endoscopy.Generic
