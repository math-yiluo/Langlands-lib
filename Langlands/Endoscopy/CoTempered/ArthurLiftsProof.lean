import Langlands.Endoscopy.CoTempered.ArthurLifts
import Langlands.Endoscopy.CoTempered.WeylInversionsProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.TitsProductProof
import Langlands.Endoscopy.GenericIntertwining.PadicClassicalProof

/-! # The correction of the Tits lifts on a stabilized Arthur parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned
open _root_.Langlands.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open PadicLift Aubert.General WeylInversions
open scoped Classical Pointwise

universe u v l g r o

variable {k : Kind} {n : ℕ} {L : Levi k n}

private theorem label_height (h : L.Standard) {z : Lattice n} (hz : z ∈ labels L) :
    0 < dotProduct z (fun i => (n : ℤ) - i.val) := by
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hz
  have hp := Coroot.height_pos hα
  unfold fold
  split
  · exact hp
  · have hg : L.galois.act α ∈ positive k n := by
      rw [← h.2.1]
      exact Finset.mem_image_of_mem L.galois.act hα
    rw [add_dotProduct]
    exact add_pos hp (Coroot.height_pos hg)

private theorem unsigned (h : L.Standard) {z : Lattice n} (hz : z ∈ labels L ∪ -labels L) :
    ((if z ∈ labels L then z else -z) ∈ positive k n) ↔ z ∈ positive k n ∪ -positive k n := by
  rw [Finset.mem_union, Finset.mem_neg']
  by_cases hp : z ∈ labels L
  · rw [ite_eq_left hp, or_iff_left]
    intro hn
    have hu := label_height h hp
    have hv := Coroot.height_pos hn
    rw [neg_dotProduct] at hv
    omega
  · rw [ite_eq_right hp, or_iff_right]
    intro hn
    have hu := label_height h (Finset.mem_neg'.mp ((Finset.mem_union.mp hz).resolve_left hp))
    have hv := Coroot.height_pos hn
    rw [neg_dotProduct] at hu
    omega

private theorem shape_move (h : L.Standard) {a : Signed n} (ha : a.valid k)
    {z : Lattice n} (hz : z ∈ labels L ∪ -labels L)
    (hz' : a.act z ∈ labels L ∪ -labels L) : shape L (a.act z) = shape L z := by
  have e : a.act z ∈ positive k n ∪ -positive k n ↔ z ∈ positive k n ∪ -positive k n := by
    refine ⟨fun hx => ?_, fun hx => Coroot.act_mem_union ha hx⟩
    simpa only [Signed.inverse_act_act] using Coroot.act_mem_union (Signed.valid_inverse ha) hx
  unfold shape
  simp only [unsigned h hz, unsigned h hz', e]

/-- The Tits product supplies the source correction, and the normalizing
factors of the three individual elements absorb it on sections. -/
theorem arthurLifts : ArthurLiftsStatement.{u,v,l,g,r,o} := by
  intro G _ _ _ _ V _ _ D Ω _ π t κ εhalf H
  let := H.prime
  let := H.field
  let := H.charZero
  let := H.algebra
  have h1 : (t 1).rep = 1 := by
    apply H.frame.1.1
    rw [H.matrix_eq, H.one, Pinning.matrix_id, H.frame.1.2.1]
  suffices h : ∀ a b : Ω, κ 1 = 1 ∧
      ∃ q : LiftProduct (t a) (t b) (t (b * a)), q.z ^ 2 = 1 ∧
        q.LeftCocycle q.transports_pullback (t b).transports_pullback
          (t (b * a)).transports_pullback π (κ a) (κ b) (κ (b * a)) from
    ⟨h1, (h 1 1).1, fun a b => (h a b).2⟩
  intro a b
  obtain ⟨P, x, c, A, R, J, hw, hr, hsplit, hpair, htorus⟩ := H.path a b
  have hp := ClassicalTits.productLaw H.k H.n H.E.field H.K G H.U H.L H.L H.L D
    H.frame H.frame.2.1 H.frame.2.1 (H.s a) (H.s b) (H.relative a).1 (H.relative b).1
  obtain ⟨q⟩ := hp.2.2 D D (t a) (t b) (t (b * a)) (H.matrix_eq a) (H.matrix_eq b)
    (by rw [H.matrix_eq, H.mul])
  let B := J.factors R H.e H.σ H.system H.μ H.Φ
  let lam := fun z => (B.rank z).factor
  have stable : Stable H.L B.epsilon lam (H.s a) := by
    constructor
    · intro β hβ
      have he : Nonempty (WeilDeligneRepresentation.Equiv (J.pair (move (H.s a) β))
          (J.pair β)) := by rw [hpair]; exact H.stable a β hβ
      exact conditionalEpsilonValue_eq_of_equiv H.F H.e H.σ H.system H.E H.ψ H.μ.val
        (J.cont _) (J.cont _) he.some H.Φ (1/2)
    · intro z hz
      have maps := R.maps₁
      rw [hr.rel₁, hr.rel₂, hr.step₁] at maps
      dsimp only [lam, B, PadicClassical.Parameter.factors]
      rw [shape_move H.frame.2.1 (H.relative a).1.1 hz (maps z hz)]
  obtain ⟨hunit, hf, hs, hd⟩ := weylInversions H.L (H.s a) (H.s b) B x c A hw hr stable
  have value (d : Ω) : κ d = (multiplier H.L B.epsilon lam (H.s d) : ℂ) := by
    refine (H.values d).1.trans ?_
    dsimp only [lam, B, PadicClassical.Parameter.factors]
    simp only [hpair, hsplit]
  refine ⟨by rw [value, H.one, hunit, Units.val_one], q.p, q.square, ?_⟩
  rw [value a, value b, value (b * a), H.mul, ← hf, ← hs, ← hd]
  exact padicClassical H.F H.e H.σ H.system H.E H.ψ H.μ H.w H.rec_neg H.Φ H.L H.L H.L
    H.form (H.s a) (H.s b) P x c A R hw hr J H.frame q q.p.transports_pullback
    (t b).transports_pullback (t (b * a)).transports_pullback π (by
      intro y v
      rw [htorus]
      exact H.central y v)

end Langlands.Endoscopy.CoTempered
