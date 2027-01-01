import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # Assembly of Xu's proof of (A.1) in the principal case -/

noncomputable section

namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
universe u v w i g r o a c e l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace Transfers

/-- Xu's assembly of (A.1) on a finite family of cuts `s`: if the dual distribution `T` is
the signed sum of the cut terms, if each cut term is the transfer of the sum over the Weyl
set of the induced Jacquet modules of every virtual character transferring to `Θ`, if the
signs satisfy the counting identity, and if on connected tests the dual of a virtual
character is the signed sum of its induced Jacquet modules, then transfer commutes with
Aubert duality. -/
theorem principalAubert_of_expansion (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (J : B.Duality) (Θ T : AubertFamily.Twisted D x)
    {ι : Type c} (s : Finset ι) (ε : ι → ℂ) (term : ι → AubertFamily.Twisted D x)
    (hT : ∀ f, T f = ∑ p ∈ s, ε p * term p f)
    {Ω : ι → Type e} [∀ p, Fintype (Ω p)]
    {Λ : Type l} [Fintype Λ] [DecidableEq Λ] (lev : ∀ p, Ω p → Λ)
    (IJ : Λ → (B.S.Irr (B.P x).group →₀ ℂ) →ₗ[ℂ] (B.S.Irr (B.P x).group →₀ ℂ))
    (ε' : Λ → ℂ)
    (hterm : ∀ p ∈ s, ∀ v : B.S.Irr (B.P x).group →₀ ℂ,
      (∀ f t, (D.L x).matching (D.L x).principal f t → Θ f = B.S.realize _ v t.val) →
      ∀ f t, (D.L x).matching (D.L x).principal f t →
        term p f = ∑ w : Ω p, B.S.realize _ (IJ (lev p w) v) t.val)
    (hsign : ∀ m, ∑ p ∈ s, ε p * ((Finset.univ.filter fun w : Ω p => lev p w = m).card : ℂ) =
      ε' m)
    (hJ : ∀ (v : B.S.Irr (B.P x).group →₀ ℂ) (t : B.S.ConnectedTest (B.P x).group),
      J.realize (B.P x) 0 v t.val = ∑ m, ε' m * B.S.realize _ (IJ m v) t.val) :
    D.PrincipalAubert x J Θ T := by
  intro v hv f t hm
  rw [hT, hJ]
  have hfib : ∀ p, ∑ w : Ω p, B.S.realize _ (IJ (lev p w) v) t.val =
      ∑ m, ((Finset.univ.filter fun w : Ω p => lev p w = m).card : ℂ) *
        B.S.realize _ (IJ m v) t.val := by
    intro p
    rw [← Finset.sum_fiberwise Finset.univ (lev p)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun p hp => by rw [hterm p hp v hv f t hm, hfib]]
  simp_rw [Finset.mul_sum, ← hsign, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

end Transfers
end Langlands.Endoscopy.Classification.PacketTable
