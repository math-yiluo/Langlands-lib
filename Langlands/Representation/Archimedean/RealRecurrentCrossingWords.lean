import Langlands.Representation.Archimedean.RealBlockFrobeniusWord
import Langlands.Representation.Archimedean.RealInducedSwapRecurrent

/-! # Recurrent crossing words restricted to the actual standard modules -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealRecurrentCrossingWords

open Langlands.LocalFactor.Archimedean
open InductionStages RealBlockPosition RealBlockFrobeniusMap RealStandardFiltration
open RealCharacterInducedSwap RealInducedSwapRecurrent

private theorem inclusion_of_expansion {n r : ℕ} {pre post ds es : List RealBlock}
    (hd : realRank ds = r) (he : realRank es = r)
    (hpos : realPositionCharacter es = realPositionCharacter ds)
    (hnone : ∀ p, realInducedBlockAt es p = none) :
    KFin n (pre ++ ds ++ post) ≤ KFin n (pre ++ es ++ post) :=
  kFin_le_inStages hd he hpos fun p _ h => by rw [hnone] at h; contradiction

section Mixed

variable (c : RealCharacterData) (d : ComplexCharacterData)

private theorem no_induced_lP (p : ℕ) : realInducedBlockAt (lP c d) p = none := by
  rcases p with _ | _ | _ | p <;> rfl

private theorem no_induced_lQ (p : ℕ) : realInducedBlockAt (lQ c d) p = none := by
  rcases p with _ | _ | _ | p <;> rfl

theorem characterFirst_le_expanded : KF 3 (lCD c d) ≤ KF 3 (lP c d) :=
  RealInducedSwapGeneric.kFin_le_of_conditions (posChar_lP c d) fun p _ h =>
    by rw [no_induced_lP] at h; contradiction

theorem inducedFirst_le_expanded : KF 3 (lDC c d) ≤ KF 3 (lQ c d) :=
  RealInducedSwapGeneric.kFin_le_of_conditions (posChar_lQ c d) fun p _ h =>
    by rw [no_induced_lQ] at h; contradiction

/-- The scalar crossing word for a character followed by an induced block. -/
def characterFirstWord (hA : Crossing c (chA d)) (hB : Crossing c (chB d)) :
    FrobeniusWord 3 (lP c d) (lQ c d) :=
  .cons (swapData [] [.character (chB d)] c (chA d) hA rfl)
    (.cons (swapData [.character (chA d)] [] c (chB d) hB rfl) (.nil _))

/-- The scalar crossing word for an induced block followed by a character. -/
def inducedFirstWord (hB : Crossing (chB d) c) (hA : Crossing (chA d) c) :
    FrobeniusWord 3 (lQ c d) (lP c d) :=
  .cons (swapData [.character (chA d)] [] (chB d) c hB rfl)
    (.cons (swapData [] [.character (chB d)] (chA d) c hA rfl) (.nil _))

theorem characterFirstWord_mem (hA : Crossing c (chA d)) (hB : Crossing c (chB d))
    (f : KF 3 (lCD c d)) :
    ((characterFirstWord c d hA hB).toLinearMap
        (Submodule.inclusion (characterFirst_le_expanded c d) f) :
          Langlands.GeneralLinear 3 ℝ → ℂ) ∈ KF 3 (lDC c d) := by
  let f₀ := Submodule.inclusion (characterFirst_le_expanded c d) f
  let g₀ := swapData [] [.character (chB d)] c (chA d) hA (n := 3) rfl
  let g₁ := swapData [.character (chA d)] [] c (chB d) hB (n := 3) rfl
  let H := blockFrobMap g₀ f₀
  let U := blockFrobMap g₁ H
  change (U : Langlands.GeneralLinear 3 ℝ → ℂ) ∈ KF 3 (lDC c d)
  refine mem_lDC c d U fun g hg j hj => ?_
  exact characterFirst_landing c d hA hB f H U f.2
    H.2.1.1.1.continuous U.2.1.1.1.continuous
    (fun _ hk k => blockFourierCoefficient_blockFrobMap g₀ f₀ hk k)
    (fun _ hk k => blockFourierCoefficient_blockFrobMap g₁ H hk k)
    g hg j (by simpa only [Int.abs_eq_natAbs] using hj)

theorem inducedFirstWord_mem (hB : Crossing (chB d) c) (hA : Crossing (chA d) c)
    (f : KF 3 (lDC c d)) :
    ((inducedFirstWord c d hB hA).toLinearMap
        (Submodule.inclusion (inducedFirst_le_expanded c d) f) :
          Langlands.GeneralLinear 3 ℝ → ℂ) ∈ KF 3 (lCD c d) := by
  let f₀ := Submodule.inclusion (inducedFirst_le_expanded c d) f
  let g₀ := swapData [.character (chA d)] [] (chB d) c hB (n := 3) rfl
  let g₁ := swapData [] [.character (chB d)] (chA d) c hA (n := 3) rfl
  let H := blockFrobMap g₀ f₀
  let U := blockFrobMap g₁ H
  change (U : Langlands.GeneralLinear 3 ℝ → ℂ) ∈ KF 3 (lCD c d)
  refine mem_lCD c d U fun g hg j hj => ?_
  exact inducedFirst_landing c d hB hA f H U f.2
    H.2.1.1.1.continuous U.2.1.1.1.continuous
    (fun _ hk k => blockFourierCoefficient_blockFrobMap g₀ f₀ hk k)
    (fun _ hk k => blockFourierCoefficient_blockFrobMap g₁ H hk k)
    g hg j (by simpa only [Int.abs_eq_natAbs] using hj)

variable {n : ℕ} (pre post : List RealBlock)

theorem characterFirst_le_expanded_inStages :
    KFin n (pre ++ lCD c d ++ post) ≤ KFin n (pre ++ lP c d ++ post) :=
  inclusion_of_expansion (r := 3) rfl rfl (posChar_lP c d) (no_induced_lP c d)

theorem inducedFirst_le_expanded_inStages :
    KFin n (pre ++ lDC c d ++ post) ≤ KFin n (pre ++ lQ c d ++ post) :=
  inclusion_of_expansion (r := 3) rfl rfl (posChar_lQ c d) (no_induced_lQ c d)

theorem characterFirstWord_inStages_mem (hn : realRank pre + 3 + realRank post = n)
    (hA : Crossing c (chA d)) (hB : Crossing c (chB d))
    (F : KFin n (pre ++ lCD c d ++ post)) :
    (((characterFirstWord c d hA hB).inStages pre post hn rfl).toLinearMap
        (Submodule.inclusion (characterFirst_le_expanded_inStages c d pre post) F) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (pre ++ lDC c d ++ post) :=
  (characterFirstWord c d hA hB).mem_inStages hn rfl rfl rfl
    (characterFirst_le_expanded c d) (inducedFirst_le_expanded c d)
    (characterFirst_le_expanded_inStages c d pre post)
    (inducedFirst_le_expanded_inStages c d pre post)
    (characterFirstWord_mem c d hA hB) F

theorem inducedFirstWord_inStages_mem (hn : realRank pre + 3 + realRank post = n)
    (hB : Crossing (chB d) c) (hA : Crossing (chA d) c)
    (F : KFin n (pre ++ lDC c d ++ post)) :
    (((inducedFirstWord c d hB hA).inStages pre post hn rfl).toLinearMap
        (Submodule.inclusion (inducedFirst_le_expanded_inStages c d pre post) F) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (pre ++ lCD c d ++ post) :=
  (inducedFirstWord c d hB hA).mem_inStages hn rfl rfl rfl
    (inducedFirst_le_expanded c d) (characterFirst_le_expanded c d)
    (inducedFirst_le_expanded_inStages c d pre post)
    (characterFirst_le_expanded_inStages c d pre post)
    (inducedFirstWord_mem c d hB hA) F

end Mixed

open RealInducedSwapGeneric hiding dataBC dataAC dataBD dataAD rawMap rawMap_mem_target

/-- The four-factor scalar crossing word for a pair of induced blocks. -/
def inducedPairWord (d e : ComplexCharacterData) (h : FourCrossings d e) :
    FrobeniusWord 4 (expanded d e) (expanded e d) :=
  .cons (dataBC d e h) (.cons (dataAC d e h) (.cons (dataBD d e h)
    (.cons (dataAD d e h) (.nil _))))

theorem inducedPairWord_mem (d e : ComplexCharacterData) (h : FourCrossings d e)
    (f : KF 4 (source d e)) :
    ((inducedPairWord d e h).toLinearMap (Submodule.inclusion (source_le_expanded d e) f) :
        Langlands.GeneralLinear 4 ℝ → ℂ) ∈ KF 4 (target d e) :=
  rawMap_mem_target d e h f

/-- The same four crossings in the opposite order on the disjoint middle pairs. -/
def inducedPairWord' (d e : ComplexCharacterData) (h : FourCrossings d e) :
    FrobeniusWord 4 (expanded d e) (expanded e d) :=
  .cons (dataBC d e h) (.cons (dataBD' d e h) (.cons (dataAC' d e h)
    (.cons (dataAD d e h) (.nil _))))

theorem inducedPairWord_eq (d e : ComplexCharacterData) (h : FourCrossings d e) :
    (inducedPairWord d e h).toLinearMap = (inducedPairWord' d e h).toLinearMap := by
  ext f : 1
  simp only [inducedPairWord, inducedPairWord', FrobeniusWord.toLinearMap,
    LinearMap.comp_apply, LinearMap.id_apply]
  rw [RealInducedSwapRecurrent.middle_square]

variable {n : ℕ} (pre post : List RealBlock) (d e : ComplexCharacterData)

theorem inducedPair_le_expanded_inStages :
    KFin n (pre ++ source d e ++ post) ≤ KFin n (pre ++ expanded d e ++ post) :=
  inclusion_of_expansion (r := 4) rfl rfl (pos_expanded d e) (no_induced_expanded d e)

/-- A recurrent four-crossing composite has both target windows in any ambient rank. -/
def RealRecurrentInducedPairLandingStatement
    (hn : realRank pre + 4 + realRank post = n) : Prop :=
  ∀ (h : FourCrossings d e) (F : KFin n (pre ++ source d e ++ post)),
    (((inducedPairWord d e h).inStages pre post hn rfl).toLinearMap
        (Submodule.inclusion (inducedPair_le_expanded_inStages pre post d e) F) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (pre ++ target d e ++ post)

theorem realRecurrentInducedPairLanding (hn : realRank pre + 4 + realRank post = n) :
    RealRecurrentInducedPairLandingStatement pre post d e hn := by
  intro h F
  exact (inducedPairWord d e h).mem_inStages hn rfl rfl rfl
    (source_le_expanded d e) (source_le_expanded e d)
    (inducedPair_le_expanded_inStages pre post d e)
    (inducedPair_le_expanded_inStages pre post e d)
    (inducedPairWord_mem d e h) F

theorem inducedPairWord'_inStages_mem (hn : realRank pre + 4 + realRank post = n)
    (h : FourCrossings d e) (F : KFin n (pre ++ source d e ++ post)) :
    (((inducedPairWord' d e h).inStages pre post hn rfl).toLinearMap
        (Submodule.inclusion (inducedPair_le_expanded_inStages pre post d e) F) :
          Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (pre ++ target d e ++ post) := by
  rw [← FrobeniusWord.inStages_congr (inducedPairWord_eq d e h) hn rfl]
  exact realRecurrentInducedPairLanding pre post d e hn h F

end Langlands.Archimedean.RealRecurrentCrossingWords
