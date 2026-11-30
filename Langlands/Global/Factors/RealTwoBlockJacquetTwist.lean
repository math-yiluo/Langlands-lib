import Langlands.Global.Factors.RealTwoBlockJacquetSection
import Langlands.Global.RankinSelberg.RealUniformTailInclusion
import Langlands.Representation.Archimedean.RealLeviSlices

/-! # Complex twists of real block lists -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodementProfiles

/-- The block twisted by `|·|^s` for a complex `s`. -/
def twistBlockC (s : ℂ) : RealBlock → RealBlock
  | .character d => .character (RealJacquetFrobenius.charData d.parity (d.exponent + s))
  | .induced d => .induced (characterOfParams d.weight (d.exponent + s))

/-- The list twisted by `|·|^s` for a complex `s`. -/
def twistC (s : ℂ) (ds : List RealBlock) : List RealBlock := ds.map (twistBlockC s)

theorem rank_twistBlockC (s : ℂ) (b : RealBlock) : (twistBlockC s b).rank = b.rank := by
  cases b <;> rfl

theorem realRank_twistC (s : ℂ) : ∀ ds : List RealBlock, realRank (twistC s ds) = realRank ds
  | [] => rfl
  | b :: ds => by
    change realRank (twistBlockC s b :: twistC s ds) = realRank (b :: ds)
    rw [realRank_cons, realRank_cons, rank_twistBlockC, realRank_twistC s ds]

/-- The induction blocks of a twisted list are the twisted induction blocks, of the same
weights. -/
theorem realInducedBlockAt_twistC (s : ℂ) :
    ∀ (ds : List RealBlock) (p : ℕ),
      realInducedBlockAt (twistC s ds) p =
        (realInducedBlockAt ds p).map fun d => characterOfParams d.weight (d.exponent + s)
  | [], _ => rfl
  | .character _ :: _, 0 => rfl
  | .character _ :: ds, p + 1 => by
      change realInducedBlockAt (twistC s ds) p = _
      exact realInducedBlockAt_twistC s ds p
  | .induced _ :: _, 0 => rfl
  | .induced _ :: _, 1 => rfl
  | .induced _ :: ds, p + 2 => by
      change realInducedBlockAt (twistC s ds) p = _
      exact realInducedBlockAt_twistC s ds p

/-- Expansion commutes with complex twists. -/
theorem expand_twistC (s : ℂ) :
    ∀ ds : List RealBlock, RealPrincipalSeries.expand (twistC s ds) =
      (RealPrincipalSeries.expand ds).map (twistBlockC s)
  | [] => rfl
  | b :: ds => by
    have h1 : twistC s (b :: ds) = [twistBlockC s b] ++ twistC s ds := rfl
    rw [h1, RealJacquet.expand_append', expand_twistC s ds,
      show b :: ds = [b] ++ ds from rfl, RealJacquet.expand_append', List.map_append]
    congr 1
    cases b with
    | character c => rfl
    | induced d =>
      rw [twistBlockC, RealJacquet.expand_induced_single,
        RealJacquet.expand_induced_single]
      have hp (e : Fin 2) (u : ℂ) : (RealJacquetFrobenius.charData e u).parity = e := rfl
      have hx (e : Fin 2) (u : ℂ) : (RealJacquetFrobenius.charData e u).exponent = u := rfl
      simp only [characterOfParams_weight, characterOfParams_exponent, List.map_cons, List.map_nil,
        twistBlockC, RealInducedCharacter.ca, RealInducedCharacter.cb, RealInducedCharacter.aExp,
        RealInducedCharacter.bExp, hp, hx]
      congr 3 <;> ring

theorem map_twistBlockC_characterList {n : ℕ} (s : ℂ) (p : Fin n → Fin 2) (z : Fin n → ℂ) :
    (characterList p z).map (twistBlockC s) = characterList p (fun i => z i + s) := by
  simp only [characterList, List.map_ofFn]
  congr 1

variable {r t : ℕ}

theorem characterList_append (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) :
    characterList p₁ z₁ ++ characterList p₂ z₂ = characterList (blockCat p₁ p₂) (blockCat z₁ z₂) := by
  simp only [characterList, ← List.map_append]
  congr 1
  have h : r + t + 2 = r + 1 + (t + 1) := by omega
  conv_rhs => rw [List.ofFn_congr h, List.ofFn_add]
  congr 1
  · refine List.ofFn_inj.mpr (funext fun a => ?_)
    have ha : (Fin.cast h.symm (a.castLE (Nat.le_add_right (r + 1) (t + 1)))) =
        (blockShape r t).index (0 : Fin 2) a :=
      Fin.ext (by simp [index_zero_val])
    simp only [ha, blockCat_index_zero]
  · refine List.ofFn_inj.mpr (funext fun b => ?_)
    have hb : (Fin.cast h.symm (Fin.natAdd (r + 1) b)) = (blockShape r t).index (1 : Fin 2) b :=
      Fin.ext (by simp [index_one_val])
    simp only [hb, blockCat_index_one]

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
