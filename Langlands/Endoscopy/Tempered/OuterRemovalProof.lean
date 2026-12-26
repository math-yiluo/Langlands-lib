import Langlands.Endoscopy.Tempered.OuterRemovalStatement
import Langlands.Endoscopy.Tempered.PinnedTraceProof

/-! # Evaluating the paired operator on a twisted generic test -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a

namespace OuterRemoval

private def split (P : TablePlace.{u,v,w,i,g,r,o,a}) (N : P.p.Counts)
    (S : P.R.Splitting P.p N) (c : P.p.Class) :
    Splitting.{g,max g r,r,o} (P.R.ind P.p c) where
  I := N.Summand c.val
  V k := (P.B.group P.x).model (N.label c.val k)
  rep k := ((P.B.group P.x).model (N.label c.val k)).representation
  adm k := (N.label c.val k).property
  irr k := (N.label c.val k).val.exists_eq.choose_spec.choose
  inc := (S c).inc
  proj := (S c).proj
  retract := (S c).retract
  orthogonal := (S c).orthogonal
  total := (S c).total

private theorem normalized_sum {J : Type*} [Fintype J] {n : ℕ}
    (b : Fin n → ℂ) (A : J → Fin n → ℂ) (d : J → ℕ)
    (h : ∀ j, (∑ k, b k * A j k) = (d j : ℂ)) (hd : ∑ j, d j = 2) :
    (∑ k, b k * ((↑(2 : ℕ) : ℂ)⁻¹ * ∑ j, A j k)) = 1 := by
  simp_rw [mul_left_comm (b _) (↑(2 : ℕ) : ℂ)⁻¹, Finset.mul_sum]
  simp_rw [← Finset.mul_sum (a := (↑(2 : ℕ) : ℂ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [h, ← Nat.cast_sum, hd]
  norm_num

private theorem evaluate (P : TablePlace.{u,v,w,i,g,r,o,a}) (N : P.p.Counts)
    (S : P.R.Splitting P.p N) (he : P.B.C.kind (P.B.P P.x).group = .evenO)
    (ε : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ)
    (hdim : ∀ j, Outer.AtMostOne U χ (packetRep P.B P.x j))
    (hfix : ∀ (c : P.p.Class) (ℓ : functionals U χ (P.R.ind P.p c)) y,
      ℓ.val (P.R.selfMap P.p P.z c (P.R.ind P.p c ε y)) = ℓ.val y)
    (hcount : (∑ j : (P.B.packet P.p.residual).Occ,
      Module.finrank ℂ (functionals U χ
        (P.R.ind P.p ((P.B.packet P.p.residual).toSupport j)))) = 2)
    {n : ℕ} (b : Fin n → ℂ) (f : Fin n → P.B.S.Test (P.B.P P.x).group)
    (ht : ∀ j, Outer.ActsBy ε U χ (packetRep P.B P.x j)
      (∑ k, b k * P.B.S.theta (P.B.P P.x).group ((P.B.packet P.x).label j) (f k))) :
    (∑ k, b k * P.R.value P.p P.z (f k)) = 1 := by
  unfold PacketTable.Transfers.Operators.value
  rw [he]
  refine normalized_sum b (fun j k =>
    let c := (P.B.packet P.p.residual).toSupport j
    BaseChange.twistedDistribution (P.B.group P.x).haar (P.R.ind P.p c) (P.R.adm P.p c)
      (P.R.selfMap P.p P.z c).toLinearMap (f k)) _ ?_ hcount
  intro j
  let c := (P.B.packet P.p.residual).toSupport j
  refine pinnedTrace (P.B.group P.x).haar (P.R.ind P.p c) (P.R.adm P.p c)
    (P.R.selfMap P.p P.z c) (split P N S c) ε U χ (hfix c) ?_ b f ?_
  · intro k
    have hk := hdim (N.matchOcc ⟨j, k⟩)
    unfold packetRep at hk
    rw [N.preserves] at hk
    exact hk
  · intro k
    have hk := ht (N.matchOcc ⟨j, k⟩)
    unfold packetRep at hk
    rw [N.preserves] at hk
    exact hk

end OuterRemoval

theorem outerRemoval : OuterRemovalStatement.{u,v,w,i,g,r,o,a} := by
  intro P hP s
  obtain ⟨he, _, ⟨N, ⟨S⟩⟩, ε, U, χ, _, _, htest, hdim, hfix, hcount⟩ := hP
  obtain ⟨n, b, f, h, hmatch, hstable, ht⟩ := htest
  have hop := OuterRemoval.evaluate P N S he ε U χ hdim hfix hcount b f ht
  constructor
  · have hex : ∃ k, P.R.value P.p P.z (f k) ≠ 0 := by
      by_contra! hz
      simp [hz] at hop
    obtain ⟨k, hk⟩ := hex
    exact ⟨f k, (hmatch k).1, ⟨h k, (hmatch k).2⟩, hk⟩
  · intro e hweak
    have heq : e = 1 := by
      calc
        e = e * ∑ k, b k * P.R.value P.p P.z (f k) := by rw [hop, mul_one]
        _ = ∑ k, b k * (P.D.E P.x s).value (h k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hweak _ (hmatch k).1 _ (hmatch k).2, mul_left_comm]
        _ = 1 := hstable
    refine ⟨heq, ?_⟩
    intro φ hφ ψ hψ
    exact (hweak φ hφ ψ hψ).trans (by rw [heq, one_mul])

end Langlands.Endoscopy.Tempered
