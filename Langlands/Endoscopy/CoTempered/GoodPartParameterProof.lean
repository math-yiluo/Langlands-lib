import Langlands.Endoscopy.CoTempered.GoodPartParameter
import Langlands.Endoscopy.CoTempered.GoodPartRatioProof
import Langlands.Endoscopy.CoTempered.BadParameterProof

/-! # Determining the smaller degree by evaluation at the identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules

universe u g r i o t v k l

private theorem degree_change {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n m b : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {ρ : LRep nonarchimedean (weilSubgroup F E) m}
    {β β' : LRep nonarchimedean (weilSubgroup F E) b}
    (h : ∀ z, character φ z - character ρ z = character β z + character β' z) :
    n = b + b + m := by
  have he := sub_eq_iff_eq_add.mp (h 1)
  simp only [character, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin] at he
  exact_mod_cast he

theorem goodPartParameter : GoodPartParameterStatement.{u,g,r,i,o,t,v,k,l} := by
  intro hγ V _ _ K B x y z p q D T cat h hx hy C R hc Λ S A L b d G m a a' τ τ'
    hd ht hL hτ hπ hs
  obtain ⟨β,hB,hA⟩ := badParameter R A _ L G hd ht hL hs
  have hn := degree_change (h.numerator T cat hx hy C R hc hB)
  let M : Multiset (Piece D.factors.F D.factors.E) :=
    ⟨a,τ⟩ ::ₘ paired D.factors.lift (m.map A.piece)
  have deg : (M.map Sigma.fst).sum = q.residual.G.degree := by
    obtain ⟨ρ,hρ⟩ := realizes_of_degree (m := M) rfl
    have hd' := degree_change (segmentParameter A d m β τ τ' ρ D.factors.φπ₀ hA hτ hρ hπ)
    exact Nat.add_left_cancel (hd'.symm.trans hn)
  obtain ⟨φ,hφ⟩ := realizes_of_degree deg
  refine ⟨hn, hn ▸ Nat.le_add_left _ _, φ, β, hφ, hB, hA, ?_⟩
  exact goodPartRatio hγ T cat h hx hy C φ R hc A d m β τ τ' hB hA hτ hφ hπ hs

end Langlands.Endoscopy.CoTempered
