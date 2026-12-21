import Langlands.Endoscopy.CoTempered.EmptyGoodParameter
import Langlands.Endoscopy.CoTempered.BadParameterProof
import Langlands.Endoscopy.CoTempered.BlockParameterProof
import Langlands.Endoscopy.CoTempered.SegmentParameterProof

/-! # Cancellation in the absence of a smaller presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Filter _root_.Topology

universe u g r i o t v k l

private theorem empty_of_dim {C : ECR.Catalog.{t,v,k}} (m : Multiset C.Block)
    (h : C.dimension m = 0) : m = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons b m _ =>
    rw [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at h
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos (C.lPos b) (C.arthurPos b)))
      (Nat.add_eq_zero_iff.mp h).1)

private theorem zero_trace {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n : ℕ} (ρ : LRep nonarchimedean (weilSubgroup F E) n) (h : n = 0)
    (w : weilSubgroup F E × SL₂) : character ρ w = 0 := by
  subst n
  simp [character, Matrix.trace]

private theorem ratio_one (X : StarFactors.{u})
    (hs : ∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup X.F X.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation)
    (he : ∀ w, character (associatedArtinRep X.ψ₀) w = character X.φπ₀ w) :
    ∀ᶠ w in 𝓝[≠] 0, X.ratio w = 1 := by
  have hc : lClassOf X.numerator = lClassOf X.denominator := by
    apply class_eq_of_character_eq (hs _) (hs _)
    intro w
    rw [StarFactors.numerator, StarFactors.denominator, tensor_character, tensor_character, he]
  have hg : normalizedGamma.{u,u} X.F X.E X.numerator X.ψE X.μ =
      normalizedGamma.{u,u} X.F X.E X.denominator X.ψE X.μ :=
    congrArg (classGamma.{u,u} X.F X.E X.ψE X.μ) hc
  filter_upwards [normalizedGamma_eventually_ne_zero.{u,u} X.denominator X.ψE X.μ 0] with w hw
  rw [StarFactors.ratio, hg, div_self hw]

theorem emptyGoodParameter : EmptyGoodParameterStatement.{u,g,r,i,o,t,v,k,l} := by
  intro V _ _ K B x p D T R hx hc h0 Λ S A L b d G m y e τ' f hd ht hL hy hcy hτ' hsub hm hπ hs
  obtain ⟨β,hB,hA⟩ := badParameter R A _ L G hd ht hL hs
  have hψ : BlockParameters.AtKey p.residual T.field₀.move
      (associatedArtinRep D.factors.ψ₀) := by
    obtain ⟨ψ, hψ, htr⟩ := T.inducingParam
    exact ⟨ψ, hψ, fun w z => htr w z ((artinNorm D.factors.F D.factors.E).diagonal
      (T.field₀.move w))⟩
  have hn (w : weilSubgroup D.factors.F D.factors.E × SL₂) :
      character (associatedArtinRep D.factors.ψ₀) w =
      character β w + character (reflect D.factors.lift β) w := by
    rw [R.atKey_character hx hc hψ, ECR.Parameter.blocks, ECR.Catalog.expand, empty_of_dim _ h0,
      add_zero, Multiset.map_add, Multiset.sum_add, reflect_character,
      hB.character_eq, hB.character_eq]
    simp only [Multiset.map_map, Function.comp_def, R.dual_character]
  have hdeg : D.factors.n = b + b := by
    have h := hn 1
    simp only [character, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin] at h
    exact_mod_cast h
  obtain ⟨P,hP⟩ := exists_add_of_le hsub
  obtain ⟨τ,hτ⟩ := realizes_of_degree (m := P.map R.piece) rfl
  have hstd : A.Standard τ' (centralPart d) τ := by
    apply ((parameterSum _ _).2 hs τ').mpr
    intro w
    have hf (z : weilSubgroup D.factors.F D.factors.E × SL₂) :
        ((centralPart d).map fun s => character (R.piece (f s)).2 z).sum =
          total ((centralPart d).map A.piece) z := by
      rw [total, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun s h => hm s h z)
    rw [Multiset.map_cons, Multiset.sum_cons]
    change character τ' w = character τ w + total (paired D.factors.lift ((centralPart d).map A.piece)) w
    rw [R.atKey_character hy hcy hτ', hP, Multiset.map_add, Multiset.map_add,
      Multiset.sum_add, Multiset.sum_add, hτ.character_eq, paired_total, add_comm]
    simp only [Multiset.map_map, Function.comp_def, R.dual_character, hf]
  let M : Multiset (Piece D.factors.F D.factors.E) :=
    ⟨_,τ⟩ ::ₘ paired D.factors.lift (m.map A.piece)
  obtain ⟨ρ,hρ⟩ := realizes_of_degree (m := M) rfl
  have hdiff := segmentParameter A d m β τ τ' ρ D.factors.φπ₀ hA hstd hρ hπ
  have hzero : (M.map Sigma.fst).sum = 0 := by
    have h := sub_eq_iff_eq_add.mp (hdiff 1)
    simp only [character, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin] at h
    have : D.factors.n = b + b + (M.map Sigma.fst).sum := by exact_mod_cast h
    omega
  have he : ∀ w, character (associatedArtinRep D.factors.ψ₀) w = character D.factors.φπ₀ w := by
    intro w
    rw [hn, ← hdiff, zero_trace ρ hzero, sub_zero]
  exact ⟨hdeg, class_eq_of_character_eq (hs _) (hs _) he, ratio_one D.factors hs he⟩

end Langlands.Endoscopy.CoTempered
