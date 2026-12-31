import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticTransfer

/-! # Regrouping stable rows and cancelling local normalizations -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4700000
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe s v p r g d w m n k

/-- Sum with multiplicity over the lifted indices, even if some coefficients
vanish or different indices have the same label. -/
theorem StableLabels.fibre {α β : Type} {q : α → β} {c : β} {L : Type n} [Fintype L]
    (A : StableLabels.{n,k} q c L) (b : A.Index →₀ ℂ) :
    ((b.mapDomain A.label).mapDomain q) c = ∑ a : L, b (A.lift a).val := by
  rw [← Finsupp.mapDomain_comp]
  have he : (b.mapDomain (q ∘ A.label)) c =
      ∑ i ∈ b.support with q (A.label i) = c, b i := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  rw [he]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => (A.lift a).val) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro a _ ha
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ha, (A.lift a).property⟩
  · intro a _ _ b _ _ h
    exact A.lift.injective (Subtype.ext h)
  · intro i hi hne
    obtain ⟨a, ha⟩ := A.lift.surjective ⟨i, (Finset.mem_filter.mp hi).2⟩
    refine ⟨a, Finset.mem_univ _, ?_, ?_⟩
    · rw [ha]
      exact hne
    · exact congrArg Subtype.val ha

theorem ellipticTransfer : EllipticTransferStatement.{s,v,p,r,g,d,w,m,n,k} := by
  intro hs F _ _ K _ _ _ C N Z Φ R hb hsep hrig ψ X _ _ M D q A _ _ _ _ _ κ H _ _ J B Y σ measureData S h hi he ht
  have hempty := he.elim
    (fun hel => ((hs Φ R hb hsep hrig ψ hel (Φ.t ψ)).2.2 H (D.level S h) q hi).1) id
  obtain ⟨two, data, O, s₀, T, cover, weights, table⟩ := ht
  refine ⟨hempty, two, data, O, s₀, cover, weights, ?_⟩
  intro l hl u v hsep z hz
  choose f hf using table l hl u v hsep z hz
  let y : B.Tests := fun j => if hj : j ∈ data then f ⟨j, hj⟩ else 0
  have hy (e : data) : y e.val = f e := dite_eq_left e.property
  refine ⟨y, ?_, ?_, ?_⟩
  · intro j hj
    let e : data := ⟨j, cover hj⟩
    rw [show y j = f e from hy e]
    exact (hf e).1 hj
  · intro j hj hnot
    let e : data := ⟨j, hj⟩
    exact (hy e).trans ((hf e).2.1 hnot)
  · intro e
    obtain ⟨coeff, sign, value, scalar, row, localRows⟩ := (hf e).2.2
    rw [hy e]
    change ((Y e.val (f e)).mapDomain (q ∘ (B.M e.val).T.transfer.val)) (Φ.c ψ) = _
    rw [row, (T e).fibre coeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨stable, norm, transfer⟩ := localRows a
    rw [stable, Finset.prod_congr rfl transfer, Finset.prod_mul_distrib, ← mul_assoc (sign a), norm]

end Langlands.Endoscopy.GlobalPacket.Exhaustion
