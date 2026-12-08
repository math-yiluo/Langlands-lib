import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAdjacentIntegralGeometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardBlockModel
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Mathlib.Data.Fin.Tuple.Take

/-! Taking a two-block slice of a real standard module for an adjacent intertwining integral. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open LeviTensor RealComplexTwist InductionStages

set_option backward.isDefEq.respectTransparency false

namespace AdjacentIntegral

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}

/-- Read the two selected entries of a block-indexed family in their source order. -/
def pairEntries {A : Type*} (i j : Fin B.length) (x : Fin B.length → A) : Fin 2 → A :=
  ![x i, x j]

@[simp] theorem pairEntries_zero {A : Type*} (x : Fin B.length → A) : pairEntries i j x 0 = x i := rfl

@[simp] theorem pairEntries_one {A : Type*} (x : Fin B.length → A) : pairEntries i j x 1 = x j := rfl

local notation "Q" => pairShape B (i := i) (j := j)
local notation "σ₂" => Equiv.swap (0 : Fin 2) 1
local notation "π[" x "]" => realStandardSingletonBlocks B x
local notation "π₂[" x "]" => realStandardSingletonBlocks Q (pairEntries i j x)

/-- The selected real standard blocks have the size of the two-block shape. -/
theorem pairRanks (x : Fin B.length → RealBlock) (hx : ∀ l, (x l).rank = B.size l) :
    ∀ l, (pairEntries i j x l).rank = (Q).size l := by
  intro l
  fin_cases l
  · exact hx i
  · exact hx j

private theorem twistedList_take_rank (x : Fin B.length → RealBlock) (t : Fin B.length → ℂ)
    (hx : ∀ l, (x l).rank = B.size l) :
    realRank ((realTwistedList x t).take i.val) = offset B i := by
  unfold realTwistedList
  rw [← Fin.ofFn_take_eq_take_ofFn i.isLt.le, realRank, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, Fin.take, realBlockComplexTwist_rank, hx, offset]
  change _ = (B.indexEquiv ⟨i, ⟨0, B.positive i⟩⟩).val
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, add_zero]

private theorem twistedList_pair_rank (x : Fin B.length → RealBlock) (t : Fin B.length → ℂ)
    (hx : ∀ l, (x l).rank = B.size l) :
    realRank (realTwistedList (pairEntries i j x) (pairEntries i j t)) = B.size i + B.size j :=
  realRank_twistedList (B := Q) _ _ (pairRanks x hx)

private theorem twistedList_eq_append_pair (hij : i.val + 1 = j.val)
    (x : Fin B.length → RealBlock) (t : Fin B.length → ℂ) :
    realTwistedList x t = (realTwistedList x t).take i.val ++
      realTwistedList (pairEntries i j x) (pairEntries i j t) ++
      (realTwistedList x t).drop (j.val + 1) := by
  let L := realTwistedList x t
  have hi : i.val < L.length := by simp [L, realTwistedList]
  have hj : j.val < L.length := by simp [L, realTwistedList]
  have hd : L.drop i.val =
      [realBlockComplexTwist (t i) (x i), realBlockComplexTwist (t j) (x j)] ++
      L.drop (j.val + 1) := by
    rw [List.drop_eq_getElem_cons hi, hij, List.drop_eq_getElem_cons hj]
    simp [L, realTwistedList]
  calc
    L = L.take i.val ++ L.drop i.val := (List.take_append_drop _ _).symm
    _ = _ := by
      rw [hd, ← List.append_assoc]
      rfl

/-- At each ambient compact point, the standard slice belongs to the induced space of the
selected two blocks, with the two selected spectral parameters. -/
def pairSlice (hij : i.val + 1 = j.val) (x : Fin B.length → RealBlock)
    (hx : ∀ l, (x l).rank = B.size l) (t : Fin B.length → ℂ) (k : unitaryCompact ℝ N)
    (f : inducedKFinite (π[x]) t) : inducedKFinite (π₂[x]) (pairEntries i j t) := by
  refine ⟨InductionStages.slice (bound B hij) k.val f.val, ?_⟩
  rw [inducedKFinite_realStandardSingletonBlocks _ (pairRanks x hx)]
  have hf : f.val ∈ KFin N (realTwistedList x t) := by
    change f.val ∈ kFiniteFunctions (realStandardModule N (realTwistedList x t)) (unitaryCompact ℝ N)
    rw [← inducedKFinite_realStandardSingletonBlocks x hx]
    exact f.2
  rw [twistedList_eq_append_pair hij x t] at hf
  exact slice_mem_kFin (bound B hij) (twistedList_take_rank x t hx)
    (twistedList_pair_rank x t hx) k.2 hf

private theorem changeExponents_apply_compact {n : ℕ} {C : BlockShape n} (π : Blocks ℝ C)
    (s t : Fin C.length → ℂ) (f : inducedKFinite π s) {g : Langlands.GeneralLinear n ℝ}
    (hg : g ∈ unitaryCompact ℝ n) : (changeExponents C π s t f).val g = f.val g := by
  have h := congrFun (congrFun (compactRestriction_changeExponents C π s t f) ⟨g, hg⟩) 1
  simpa [compactRestriction, Archimedean.slice, inducingCharacter] using h

/-- The local slice is compatible with the flat identifications of the compact pictures. -/
theorem pairSlice_changeExponents (hij : i.val + 1 = j.val) (x : Fin B.length → RealBlock)
    (hx : ∀ l, (x l).rank = B.size l) (s t : Fin B.length → ℂ) (k : unitaryCompact ℝ N)
    (f : inducedKFinite (π[x]) s) :
    pairSlice hij x hx t k (changeExponents B (π[x]) s t f) =
      changeExponents Q (π₂[x]) (pairEntries i j s) (pairEntries i j t)
        (pairSlice hij x hx s k f) := by
  let H := pairSlice hij x hx t k (changeExponents B (π[x]) s t f)
  let G := changeExponents Q (π₂[x]) (pairEntries i j s) (pairEntries i j t) (pairSlice hij x hx s k f)
  have hκ (u : Langlands.GeneralLinear (B.size i + B.size j) ℝ) (hu : u ∈ unitaryCompact ℝ _) :
      H.val u = G.val u := by
    dsimp only [G]
    rw [changeExponents_apply_compact _ _ _ _ hu]
    change InductionStages.slice (bound B hij) k.val (changeExponents B (π[x]) s t f).val u =
      InductionStages.slice (bound B hij) k.val f.val u
    rw [InductionStages.slice_apply, InductionStages.slice_apply,
      changeExponents_apply_compact _ _ _ _ (mul_mem (blockEmb_mem_unitaryCompact _ hu) k.2)]
  let D := realTwistedList (pairEntries i j x) (pairEntries i j t)
  let V := kFiniteFunctions (realStandardModule (B.size i + B.size j) D)
    (unitaryCompact ℝ (B.size i + B.size j))
  have hV : inducedKFinite (π₂[x]) (pairEntries i j t) = V :=
    inducedKFinite_realStandardSingletonBlocks _ (pairRanks x hx) _
  have hH : H.val ∈ V := by rw [← hV]; exact H.2
  have hG : G.val ∈ V := by rw [← hV]; exact G.2
  change H = G
  apply Subtype.ext
  funext u
  obtain ⟨aa, v, κ, hκ', rfl⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact u
  rw [hH.1.1.2 aa v κ, hG.1.1.2 aa v κ, hκ κ hκ']

/-- The ambient integral coefficient at a compact point is the two-block integral applied to
the corresponding slice and evaluated at the identity. -/
theorem integral_eq_pairSlice (hij : i.val + 1 = j.val) (ν : Measure ℝ) [SigmaFinite ν]
    (x : Fin B.length → RealBlock) (hx : ∀ l, (x l).rank = B.size l) (t : Fin B.length → ℂ)
    (k : unitaryCompact ℝ N) (f : inducedKFinite (π[x]) t) :
    (∫ y : InversionCoordinates B (Equiv.swap i j) → ℝ,
      f.val (inversionIntegralArgument (B := B) (Equiv.swap i j) y k.val) ∂(Measure.pi fun _ => ν)) =
    (∫ y : InversionCoordinates Q σ₂ → ℝ,
      (pairSlice hij x hx t k f).val (inversionIntegralArgument (B := Q) σ₂ y 1) ∂(Measure.pi fun _ => ν)) := by
  rw [← (measurePreserving_coordinateEquiv B hij ν).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change f.val (inversionIntegralArgument (B := B) (Equiv.swap i j) _ k.val) =
    InductionStages.slice (bound B hij) k.val f.val (inversionIntegralArgument (B := Q) σ₂ y 1)
  rw [inversionIntegralArgument_eq B hij, InductionStages.slice_apply,
    sliceFactor_of_abs_det_eq_one (abs_det_pairArgument B y), one_mul]

end AdjacentIntegral
end Langlands.NormalizedIntertwining.Archimedean
