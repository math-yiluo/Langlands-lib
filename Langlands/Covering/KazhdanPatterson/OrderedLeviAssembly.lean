import Langlands.Covering.KazhdanPatterson.BlockCoordinateIntervals
import Langlands.Covering.KazhdanPatterson.CoordinateComposition
import Langlands.GroupTheory.ProductCocycleComparison
import Langlands.Group.GL.BlockDeterminant
import Langlands.Group.GL.TriangularParabolic
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.Data.Finset.Piecewise

/-! # Ordered assembly of a block cocycle -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (sectionMap sectionMap_mul)

attribute [local instance] trivialCoefficientAction

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CommGroup A] {M : ι → Type*} [∀ i, Group (M i)]
  (σ τ : CentralTwoCocycle (∀ i, M i) A)
  (hsame : ∀ i (x y : M i), σ (Pi.mulSingle i x, Pi.mulSingle i y) = τ (Pi.mulSingle i x, Pi.mulSingle i y))
  (hcross : ∀ i j, i ≠ j → ∀ (x : M i) (y : M j),
    σ (Pi.mulSingle i x, Pi.mulSingle j y) / σ (Pi.mulSingle j y, Pi.mulSingle i x) =
      τ (Pi.mulSingle i x, Pi.mulSingle j y) / τ (Pi.mulSingle j y, Pi.mulSingle i x))

omit [Fintype ι] in
private theorem piecewise_one_insert_mulSingle (x : ∀ j, M j) (t : Finset ι) (i : ι) (hi : i ∉ t) :
    (insert i t).piecewise x 1 = t.piecewise x 1 * Pi.mulSingle i (x i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Finset.piecewise_insert_self, Pi.mul_apply, Finset.piecewise_eq_of_notMem _ _ _ hi,
      Pi.one_apply, Pi.mulSingle_eq_same, one_mul]
  · simp only [Finset.piecewise_insert_of_ne _ _ _ hj, Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, mul_one]

include hsame hcross in
/-- The comparison cochain is trivial when the two cocycles give the same factors for
adjunction of each block to a product of later blocks. -/
theorem productCocycle_eq_of_tail
    (htail : ∀ i (x : ∀ j, M j) (y : M i), (∀ j ≤ i, x j = 1) →
      σ (x, Pi.mulSingle i y) = τ (x, Pi.mulSingle i y)) (x y : ∀ i, M i) :
    σ (x, y) = τ (x, y) := by
  let R := ratioCocycle σ τ
  let L := productRatioSplitting σ τ hsame hcross
  have hL (z : ∀ i, M i) : L z = sectionMap R z := by
    have hprod (t : Finset ι) : L (t.piecewise z 1) = sectionMap R (t.piecewise z 1) := by
      induction t using Finset.induction_on_min with
      | empty =>
        rw [Finset.piecewise_empty, map_one]
        rfl
      | insert i t hlt ih =>
        have hi : i ∉ t := fun h => (lt_irrefl i) (hlt i h)
        have hones (j) (hj : j ≤ i) : t.piecewise z 1 j = 1 :=
          Finset.piecewise_eq_of_notMem _ _ _ (fun hj' => (not_lt_of_ge hj) (hlt j hj'))
        rw [piecewise_one_insert_mulSingle z t i hi, map_mul L, ih]
        change sectionMap R (t.piecewise z 1) * productRatioSplitting σ τ hsame hcross (Pi.mulSingle i (z i)) = _
        rw [productRatioSplitting_mulSingle, sectionMap_mul]
        change NormalizedTwoCocycle.Extension.inl R (ratioCocycle σ τ (t.piecewise z 1, Pi.mulSingle i (z i))) * _ = _
        rw [ratioCocycle_apply, htail i _ _ hones, div_self', map_one, one_mul]
    simpa only [Finset.piecewise_univ] using hprod Finset.univ
  have hcochain (z : ∀ i, M i) : (productComparisonMapData σ τ hsame hcross).cochain z = 1 := by
    change (L z).left⁻¹ = 1
    rw [hL]
    exact inv_one
  simpa only [hcochain, MonoidHom.id_apply, smul_one, one_mul, mul_one] using
    (productComparisonMapData σ τ hsame hcross).compatible x y

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)

attribute [local instance] trivialCoefficientAction

variable {s : ℕ} (B : BlockShape s)

/-- The entire coordinate interval following block `i` in the ambient matrix. -/
def leviTailEmbedding (i : Fin B.length) : Fin (s - (leviBlockOffset B i + B.size i)) ↪ Fin s :=
  intervalCoordinateEmbedding (leviBlockOffset B i + B.size i) (by
    have := leviBlockOffset_add_size_le B i
    omega)

/-- A later block starts at or beyond the end of an earlier block. -/
theorem leviBlockOffset_add_size_le_of_lt {i j : Fin B.length} (hij : i < j) :
    leviBlockOffset B i + B.size i ≤ leviBlockOffset B j := by
  have hi := B.positive i
  let a : Fin (B.size i) := ⟨B.size i - 1, by omega⟩
  let b : Fin (B.size j) := ⟨0, B.positive j⟩
  have h := B.index_lt_index_of_block_lt hij a b
  change (B.index i a).val < (B.index j b).val at h
  simp only [Langlands.CuspidalSupport.LeviAdmissibility.index_val, a, b, Nat.add_zero] at h
  unfold leviBlockOffset
  omega

variable {F A : Type*} [Field F] [CommGroup A]

/-- A Levi element supported in later blocks belongs to the general linear group inserted
on the complete coordinate tail after the given block. -/
theorem leviEmbedding_mem_tailRange (i : Fin B.length) (x : B.Levi F) (hx : ∀ j ≤ i, x j = 1) :
    B.leviEmbedding F x ∈ (glCoordinateEmbedding (leviTailEmbedding B i)).range := by
  let S := (glCoordinateEmbedding (R := F) (leviTailEmbedding B i)).range
  change x ∈ S.comap (B.leviEmbedding F)
  apply Submonoid.pi_mem_of_mulSingle_mem x
  intro j
  change ambientBlock B j (x j) ∈ S
  by_cases hj : i < j
  · let a := leviBlockOffset B i + B.size i
    let b := leviBlockOffset B j
    have h₁ : a ≤ b := leviBlockOffset_add_size_le_of_lt B hj
    have h₂ : b + B.size j ≤ s := leviBlockOffset_add_size_le B j
    let f : Fin (B.size j) ↪ Fin (s - a) := intervalCoordinateEmbedding (b - a) (by omega)
    have hf : f.trans (leviTailEmbedding B i) = B.index j := by
      apply Function.Embedding.ext
      intro k
      apply Fin.ext
      simp only [Function.Embedding.trans_apply, leviTailEmbedding, intervalCoordinateEmbedding_val,
        Langlands.CuspidalSupport.LeviAdmissibility.index_val, f, b]
      change a + (b - a + k.val) = b + k.val
      omega
    refine ⟨glCoordinateEmbedding f (x j), ?_⟩
    change ((glCoordinateEmbedding (leviTailEmbedding B i)).comp (glCoordinateEmbedding f)) (x j) = _
    rw [glCoordinateEmbedding_comp, hf, ambientBlock_eq_glCoordinateEmbedding]
  · rw [hx j (le_of_not_gt hj), map_one]
    exact S.one_mem

/-- In the zero-twist block model the mixed factor is one when the first element is
supported after the block of the second element. -/
theorem blockLeviCocycle_tail_single (κ : ∀ j : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size j) F) A)
    (H : Fˣ →* Fˣ →* A) (i : Fin B.length) (x : B.Levi F) (y : GeneralLinear (B.size i) F)
    (hx : ∀ j ≤ i, x j = 1) : blockLeviCocycle B κ H 0 (x, leviBlockInclusion B i y) = 1 := by
  rw [blockLeviCocycle_apply, blockInternalCocycle_apply, blockDeterminants_leviBlockInclusion,
    torusPairing_apply, zpow_zero, mul_one]
  have hinner : (∏ j, κ j (x j, (leviBlockInclusion B i y) j)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    change κ j (x j, (Pi.mulSingle i y : B.Levi F) j) = 1
    by_cases hj : j = i
    · subst j
      rw [hx i le_rfl, NormalizedTwoCocycle.one_left]
    · rw [Pi.mulSingle_eq_of_ne hj, NormalizedTwoCocycle.one_right]
  rw [hinner, one_mul]
  apply Finset.prod_eq_one
  rintro ⟨j, k⟩ hk
  change H (determinant (x j)) ((Pi.mulSingle i (determinant y) : Fin B.length → Fˣ) k) = 1
  by_cases hki : k = i
  · subst k
    have hji := (Finset.mem_filter.mp hk).2
    rw [hx j hji.le, map_one, map_one, MonoidHom.one_apply]
  · rw [Pi.mulSingle_eq_of_ne hki, map_one]

/-- The determinant of a standard Levi element is the product of the block determinants. -/
theorem determinant_leviEmbedding_eq_prod (x : B.Levi F) :
    determinant (B.leviEmbedding F x) = ∏ i, blockDeterminants B x i := by
  simpa only [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section, blockDeterminants_apply] using
    GeneralLinear.determinant_blockParabolic B (B.leviInParabolic F x)

end Langlands.KazhdanPatterson
