import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentContinuation

/-! # Compatibility of the adjacent slices under exchange -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric RankinSelberg

universe uF uV

private def blockInclusion {R : Type uF} [CommRing R] {N d : ℕ} (D : BlockShape N)
    (m : Fin D.length) (h : D.size m = d) : GeneralLinear d R →* GeneralLinear N R :=
  (D.leviEmbedding R).comp <|
    (MonoidHom.mulSingle (fun a : Fin D.length => GeneralLinear (D.size a) R) m).comp
      (GeneralLinear.reindex (finCongr h)).symm.toMonoidHom

private theorem blockInclusion_rankCast {R : Type uF} [CommRing R] {N d d' : ℕ}
    (D D' : BlockShape N) (m : Fin D.length) (m' : Fin D'.length)
    (hD : D' = D) (hm : m'.val = m.val) (hd : d' = d) (h : D.size m = d) (h' : D'.size m' = d')
    (g : GeneralLinear d R) :
    blockInclusion D' m' h' (GeneralLinear.reindex (finCongr hd.symm) g) =
      blockInclusion D m h g := by
  subst D'
  have hidx : m' = m := Fin.ext hm
  subst m'
  subst d'
  rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "t" => Equiv.swap i j
local notation "B'" => permutedShape B t
local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "D'" => BlockShape.adjacentMerge (B') i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "m'" => BlockShape.adjacentMergeIndex (B') i.val bound
local notation "d" => B.size i + B.size j

/-- The embeddings before and after the adjacent exchange have the same
matrix entries after transport of the pair rank. -/
theorem adjacentPairEmbedding_swap (g : GeneralLinear d F.Carrier) :
    adjacentPairEmbedding (F := F) (B') hij
        (GeneralLinear.reindex
          (finCongr (adjacentPairSwapRank B (i := i) (j := j)).symm) g) =
      adjacentPairEmbedding (F := F) B hij g :=
  blockInclusion_rankCast D D' m m' (adjacentMerge_permutedShape B hij) rfl
    (adjacentPairSwapRank B (i := i) (j := j))
    (adjacentMergedRank B hij) (adjacentMergedRank (B') hij) g

variable {T : F.TopologicalData}

/-- Transport the maximal compact subgroup along equality of matrix ranks. -/
def maximalCompactRankCast {r r' : ℕ} (h : r = r') :
    maximalCompact T r ≃* maximalCompact T r' := by
  subst r'
  exact MulEquiv.refl _

theorem maximalCompactRankCast_val {r r' : ℕ} (h : r = r') (k : maximalCompact T r) :
    (maximalCompactRankCast h k).val = GeneralLinear.reindex (finCongr h) k.val := by
  subst r'
  rfl

local notation "hd" => adjacentPairSwapRank B (i := i) (j := j)

private theorem adjacentPairCompactPoint_swap (g : maximalCompact T N)
    (k : maximalCompact T d) :
    adjacentPairCompactPoint (B') hij g (maximalCompactRankCast (hd).symm k) =
      adjacentPairCompactPoint B hij g k := by
  apply Subtype.ext
  change adjacentPairEmbedding (F := F) (B') hij
    (maximalCompactRankCast (hd).symm k).val * g.val =
      adjacentPairEmbedding (F := F) B hij k.val * g.val
  rw [maximalCompactRankCast_val]
  exact congrArg (· * g.val) (adjacentPairEmbedding_swap B hij k.val)

variable (π : Blocks.{uF, uV} T B)

local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "π'" => permutedBlocks (T := T) (B := B) t π
local notation "R" => B.adjacentRefinement i.val bound
local notation "e" => B.adjacentBlockEquiv i.val bound
local notation "OutsideIndex" => ({m}ᶜ : Set (Fin (BlockShape.length (D))))
set_option quotPrecheck false in
local notation "V" => (fun a : OutsideIndex =>
  PiTensorProduct ℂ (fun b : Fin (R a).length => ↥(π (e ⟨a, b⟩))))
set_option quotPrecheck false in
local notation "W" => (fun a : OutsideIndex =>
  PiTensorProduct ℂ (fun b : Fin (R a).length => ↥(π ((t).symm (e ⟨a, b⟩)))))

private def adjacentOutsideTensorSwap : PiTensorProduct ℂ (V) ≃ₗ[ℂ] PiTensorProduct ℂ (W) :=
  PiTensorProduct.congr (fun a : OutsideIndex => adjacentSlotValueSwap B hij π 0 a)

/-- Transport an outside functional to the compact slice for the swapped blocks. -/
def adjacentCompactOutsideDualSwap (α : AdjacentCompactOutsideDual B hij π) :
    AdjacentCompactOutsideDual (B') hij (π') :=
  α.comp (adjacentOutsideTensorSwap B hij π).symm.toLinearMap

private theorem adjacentOutsideTensorSwap_tprod (v : ∀ a, π a) :
    adjacentOutsideTensorSwap B hij π
        (PiTensorProduct.tprod ℂ (fun a : OutsideIndex =>
          PiTensorProduct.tprod ℂ (fun b : Fin (R a).length => v (e ⟨a, b⟩)))) =
      PiTensorProduct.tprod ℂ (fun a : OutsideIndex =>
        PiTensorProduct.tprod ℂ (fun b : Fin (R a).length => v ((t).symm (e ⟨a, b⟩)))) := by
  exact (PiTensorProduct.congr_tprod
    (fun a : OutsideIndex => adjacentSlotValueSwap B hij π 0 a) _).trans
      (congrArg (PiTensorProduct.tprod ℂ)
        (funext fun a : OutsideIndex => adjacentSlotValueSwap_tprod B hij π 0 a v))

/-- After pair rank and shape transport, the contraction on the swapped
ambient coefficients agrees with the reindexed contraction. -/
theorem adjacentPairCompactValue_swap (α : AdjacentCompactOutsideDual B hij π)
    (v : BlockTensor T (B') (π')) :
    adjacentPairSwapValueEquiv B hij π
        (adjacentPairCompactValue (B') hij (π') (adjacentCompactOutsideDualSwap B hij π α) v) =
      tensorReindex (ρ) (τ)
        (adjacentPairCompactValue B hij π α ((tensorReindex π (t)).symm v)) := by
  let E := tensorReindex π (t)
  let E₂ := tensorReindex (ρ) (τ)
  let K := adjacentPairSwapValueEquiv B hij π
  let L := adjacentPairCompactValue B hij π α
  let α' := adjacentCompactOutsideDualSwap B hij π α
  let L' := adjacentPairCompactValue (B') hij (π') α'
  have h : K.toLinearMap.comp (L'.comp E.toLinearMap) = E₂.toLinearMap.comp L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    let x' : ∀ a, (π') a := fun a => x ((t).symm a)
    let U : PiTensorProduct ℂ (V) := PiTensorProduct.tprod ℂ (fun a : OutsideIndex =>
      PiTensorProduct.tprod ℂ (fun b : Fin (R a).length => x (e ⟨a, b⟩)))
    let U' : PiTensorProduct ℂ (W) := PiTensorProduct.tprod ℂ (fun a : OutsideIndex =>
      PiTensorProduct.tprod ℂ (fun b : Fin (R a).length => x ((t).symm (e ⟨a, b⟩))))
    let q := PiTensorProduct.tprod ℂ (adjacentPairTensorEntry B hij π x)
    let q' := PiTensorProduct.tprod ℂ (adjacentPairTensorEntry (B') hij (π') x')
    have hE : E (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ x' :=
      PiTensorProduct.reindex_tprod (t) x
    have hU : adjacentOutsideTensorSwap B hij π U = U' :=
      adjacentOutsideTensorSwap_tprod B hij π x
    have hα : α' U' = α U := congrArg α ((adjacentOutsideTensorSwap B hij π).symm_apply_eq.mpr hU.symm)
    have hL : L (PiTensorProduct.tprod ℂ x) = α U • q :=
      (adjacentPairSliceValue_tprod B hij π 0 α x).trans
        (congrArg (fun y => α U • y) (adjacentMergedValueEquiv_symm_tprod_apply B hij π 0 x))
    have hL' : L' (PiTensorProduct.tprod ℂ x') = α' U' • q' :=
      (adjacentPairSliceValue_tprod (B') hij (π') 0 α' x').trans
        (congrArg (fun y => α' U' • y)
          (adjacentMergedValueEquiv_symm_tprod_apply (B') hij (π') 0 x'))
    change K (L' (E (PiTensorProduct.tprod ℂ x))) = E₂ (L (PiTensorProduct.tprod ℂ x))
    calc
      _ = K (L' (PiTensorProduct.tprod ℂ x')) := congrArg (fun w => K (L' w)) hE
      _ = K (α' U' • q') := congrArg K hL'
      _ = α' U' • K q' := K.map_smul _ _
      _ = α U • E₂ q := congrArg₂ (· • ·) hα (adjacentPairSwapValueEquiv_tprod B hij π x)
      _ = E₂ (α U • q) := (E₂.map_smul _ _).symm
      _ = _ := congrArg E₂ hL.symm
  have hv := DFunLike.congr_fun h (E.symm v)
  change K (L' (E (E.symm v))) = E₂ (L (E.symm v)) at hv
  exact (congrArg (fun y => K (L' y)) (E.apply_symm_apply v).symm).trans hv

/-- The compact output map for the adjacent operator is the slice on the
swapped inducing data, expressed in the permuted pair chart. -/
theorem adjacentPairCompactOutputMap_swap (α : AdjacentCompactOutsideDual B hij π)
    (g : maximalCompact T N) (f : CompactChart T (B') (π')) (k : maximalCompact T d) :
    adjacentPairSwapValueEquiv B hij π
        (adjacentPairCompactMap (B') hij (π')
          (adjacentPairCompactValue (B') hij (π') (adjacentCompactOutsideDualSwap B hij π α))
          g f (maximalCompactRankCast (hd).symm k)) =
      adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g f k := by
  change adjacentPairSwapValueEquiv B hij π
    (adjacentPairCompactValue (B') hij (π') (adjacentCompactOutsideDualSwap B hij π α)
      (f (adjacentPairCompactPoint (B') hij g (maximalCompactRankCast (hd).symm k)))) = _
  exact (congrArg (fun y => adjacentPairSwapValueEquiv B hij π
    (adjacentPairCompactValue (B') hij (π') (adjacentCompactOutsideDualSwap B hij π α) (f y)))
    (adjacentPairCompactPoint_swap B hij g k)).trans
      (adjacentPairCompactValue_swap B hij π α (f (adjacentPairCompactPoint B hij g k)))

end Langlands.NormalizedIntertwining
