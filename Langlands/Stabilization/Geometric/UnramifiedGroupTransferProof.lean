import Langlands.Stabilization.Geometric.UnramifiedGroupTransfer
import Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof

/-!
# Proof of Corollary 8.2 of the stable trace formula

Proposition 8.1 for `M = G` is read off from the expression of `r^G(ℓ)` as an endoscopic sum,
and the transfer identity (8.3) is checked one stable basis element at a time.
-/

noncomputable section

open Langlands.Global

universe u v w u' v' w'

namespace Langlands.Stabilization.Geometric

/-- Proposition 8.1 for `M = G` (STF I, §8, p. 107). -/
theorem unramifiedGroupTransfer : UnramifiedGroupTransferStatement.{u,v,w,u',v',w'} := by
  intro X p m e₀ hone hc hself M l
  rw [X.transferred_eq_endoscopic p m M l, UnramifiedLeviSystem.endoscopicExpression,
    Fintype.sum_eq_single e₀ (fun e he => absurd (hone e) he), hc, one_mul]
  have hq := X.target_quasiSplit p m e₀
  split_ifs with hU
  · have : IsEmpty {e : X.Ext _ (X.trivial _ hq) // e ≠ X.self _ hq} :=
      ⟨fun e => e.2 (hself hq e.1)⟩
    rw [X.stableFunction_eq _ hq hU, Fintype.sum_empty, sub_zero]
  · exact X.stableFunction_eq_zero _ _ hU

/-- Corollary 8.2 of STF I, (8.3), on the stable bases. -/
theorem unramifiedTransferMatching : UnramifiedTransferMatchingStatement.{u} := by
  intro F _ _ _ G H Z ζ Z' ζ' V S TV DV TS DS TV' DV' TS' DS' P I P' I' u u' unram _
    imageV imageS ell hprod h82 f f' hV hcov d hd
  obtain ⟨d', hd', l', hl', rfl⟩ | ⟨h0, h0'⟩ := hcov d hd
  swap
  · rw [h0']
    split_ifs
    · exact h0
    · exact map_zero _
  have h1 := h82 l' hl'
  have h2 := hV d' hd'
  simp only [GlobalCentralTorus.UnramifiedProduct.Indexed.stableUnramifiedOrbital] at h1
  rw [hprod]
  cases hi : imageV d' with
  | none =>
    rw [hi] at h2
    simp only [Option.map_none, Option.elim_none] at h2 ⊢
    split_ifs with hU
    · rw [I'.productE_apply, h2, zero_mul]
    · exact map_zero _
  | some e =>
    rw [hi] at h2
    simp only [Option.map_some, Option.elim_some] at h2 ⊢
    rw [I.productE_apply]
    split_ifs at h1 ⊢ with hU
    · rw [I'.productE_apply, h2, h1]
    · rw [h1, mul_zero]
      exact map_zero _

/-- Corollary 8.2 of STF I (§8, pp. 107–108). -/
theorem unramifiedGroupCorollary : UnramifiedGroupCorollaryStatement.{u,v,w,u',v',w'} :=
  ⟨unramifiedGroupTransfer, unramifiedTransferMatching⟩

end Langlands.Stabilization.Geometric
