import Langlands.Global.GeneralLinearAdjacentSwapEulerProduct
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw

/-! # Matrix geometry of the adjacent-swap restriction

The two-block unipotent radical embeds into the ambient unipotent radical.
The two-block Levi embeds as the two adjacent ambient Levi factors, with
identity in the other factors.
-/

noncomputable section

universe u v

open CategoryTheory NumberField
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Automorphic (blockShapeSingleEmbedding)
open AdelicGroupPoints GeneralLinearGroupPoints
open CuspidalPairEisenstein (blockShape)

variable {N : ℕ} (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

local notation "C" => B.permute (B.adjacentSwap j h)
local notation "D" => BlockShape.adjacentMerge C j h
local notation "iₘ" => BlockShape.adjacentMergeIndex C j h
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin B.length)
local notation "i₁" => (Fin.mk (j + 1) h : Fin B.length)
local notation "R" => adjacentSwapSourceShape B j h

section Ring

variable {A : Type v} [CommRing A]

/-- Insertion of the two Levi blocks into the ambient Levi at the
adjacent indices. -/
def adjacentSwapLeviPair (z : (R).Levi A) : B.Levi A :=
  Pi.mulSingle i₀ (z (0 : Fin 2)) * Pi.mulSingle i₁ (z (1 : Fin 2))

private theorem adjacentSwapIndices_ne : i₀ ≠ i₁ :=
  fun e => Nat.ne_of_lt (Nat.lt_succ_self j) (congrArg Fin.val e)

@[simp]
theorem adjacentSwapLeviPair_zero (z : (R).Levi A) :
    adjacentSwapLeviPair B j h z i₀ = z (0 : Fin 2) := by
  simp only [adjacentSwapLeviPair, Pi.mul_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (adjacentSwapIndices_ne B j h), mul_one]

@[simp]
theorem adjacentSwapLeviPair_one (z : (R).Levi A) :
    adjacentSwapLeviPair B j h z i₁ = z (1 : Fin 2) := by
  simp only [adjacentSwapLeviPair, Pi.mul_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (adjacentSwapIndices_ne B j h).symm, one_mul]

theorem adjacentSwapLeviPair_of_ne (z : (R).Levi A) (i : Fin B.length)
    (hi : i.val ≠ j) (hi' : i.val ≠ j + 1) :
    adjacentSwapLeviPair B j h z i = 1 := by
  simp only [adjacentSwapLeviPair, Pi.mul_apply,
    Pi.mulSingle_eq_of_ne (fun e : i = i₀ => hi (congrArg Fin.val e)),
    Pi.mulSingle_eq_of_ne (fun e : i = i₁ => hi' (congrArg Fin.val e)), one_mul]

/-- The two-block unipotent radical maps into the unipotent radical for
the ambient parabolic. -/
theorem blockShapeSingleEmbedding_adjacentSwap_mem_unipotent
    {x : Langlands.GeneralLinear ((D).size iₘ) A} (hx : x ∈ (R).unipotentSubgroup A) :
    blockShapeSingleEmbedding D A iₘ x ∈ B.unipotentSubgroup A := by
  obtain ⟨hp, hd⟩ := ((R).mem_unipotentSubgroup_iff A x).mp hx
  let p : (R).parabolic A := ⟨x, hp⟩
  let q : B.parabolic A :=
    ⟨blockShapeSingleEmbedding D A iₘ x, blockShapeSingleEmbedding_mem_parabolic B j h x hp⟩
  have hRp : (R).leviProjection A p = 1 := ((R).mem_unipotentRadical_iff A p).mpr hd
  have hBq (i : Fin B.length) : B.leviProjection A q i = 1 := by
    by_cases hi : i.val = j
    · obtain rfl : i = i₀ := Fin.ext hi
      rw [leviProjection_singleEmbedding_zero B j h x hp]
      exact congrFun hRp (0 : Fin 2)
    · by_cases hi' : i.val = j + 1
      · obtain rfl : i = i₁ := Fin.ext hi'
        rw [leviProjection_singleEmbedding_one B j h x hp]
        exact congrFun hRp (1 : Fin 2)
      · exact leviProjection_singleEmbedding_of_ne B j h x hp i hi hi'
  exact (B.mem_unipotentSubgroup_iff A q.val).mpr
    ⟨q.property, (B.mem_unipotentRadical_iff A q).mp (funext hBq)⟩

/-- Inserting a point of the two-block Levi in the merged block is the
ambient block-diagonal point obtained from its two components. -/
theorem blockShapeSingleEmbedding_adjacentSwap_leviEmbedding (z : (R).Levi A) :
    blockShapeSingleEmbedding D A iₘ ((R).leviEmbedding A z) =
      B.leviEmbedding A (adjacentSwapLeviPair B j h z) := by
  let p := (R).leviInParabolic A z
  let q : B.parabolic A :=
    ⟨blockShapeSingleEmbedding D A iₘ p.val,
      blockShapeSingleEmbedding_mem_parabolic B j h p.val p.property⟩
  have hproj (i : Fin B.length) :
      B.leviProjection A q i = adjacentSwapLeviPair B j h z i := by
    by_cases hi : i.val = j
    · obtain rfl : i = i₀ := Fin.ext hi
      rw [adjacentSwapLeviPair_zero, leviProjection_singleEmbedding_zero B j h p.val p.property,
        (R).leviProjection_section A z]
    · by_cases hi' : i.val = j + 1
      · obtain rfl : i = i₁ := Fin.ext hi'
        rw [adjacentSwapLeviPair_one, leviProjection_singleEmbedding_one B j h p.val p.property,
          (R).leviProjection_section A z]
      · rw [adjacentSwapLeviPair_of_ne B j h z i hi hi']
        exact leviProjection_singleEmbedding_of_ne B j h p.val p.property i hi hi'
  apply Units.ext
  apply Matrix.ext
  intro a b
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨i', b⟩, rfl⟩ := B.indexEquiv.surjective b
  change q.val (B.index i a) (B.index i' b) =
    B.leviEmbedding A (adjacentSwapLeviPair B j h z) (B.index i a) (B.index i' b)
  by_cases he : i = i'
  · subst i'
    rw [B.leviEmbedding_apply_same, ← B.leviProjection_apply A q, hproj]
  · rw [B.leviEmbedding_apply_ne A _ _ _ he]
    change blockShapeSingleEmbedding D A iₘ ((R).leviEmbedding A z) (B.index i a) (B.index i' b) = 0
    by_cases hin : (i.val = j ∨ i.val = j + 1) ∧ (i'.val = j ∨ i'.val = j + 1)
    · rcases hin with ⟨hi | hi, hi' | hi'⟩
      · exact (he (Fin.ext (hi.trans hi'.symm))).elim
      · obtain rfl : i = i₀ := Fin.ext hi
        obtain rfl : i' = i₁ := Fin.ext hi'
        rw [index_eq_merged_index_zero B j h a, index_eq_merged_index_one B j h b,
          blockShapeSingleEmbedding_apply_same]
        exact (R).leviEmbedding_apply_ne A z (i := (0 : Fin 2)) (j := (1 : Fin 2))
          a b (by decide : (0 : Fin 2) ≠ 1)
      · obtain rfl : i = i₁ := Fin.ext hi
        obtain rfl : i' = i₀ := Fin.ext hi'
        rw [index_eq_merged_index_one B j h a, index_eq_merged_index_zero B j h b,
          blockShapeSingleEmbedding_apply_same]
        exact (R).leviEmbedding_apply_ne A z (i := (1 : Fin 2)) (j := (0 : Fin 2))
          a b (by decide : (1 : Fin 2) ≠ 0)
      · exact (he (Fin.ext (hi.trans hi'.symm))).elim
    · have hnot : (∀ y, B.index i a ≠ (D).index iₘ y) ∨ (∀ y, B.index i' b ≠ (D).index iₘ y) := by
        simp only [not_and_or, not_or] at hin
        rcases hin with hi | hi
        · exact Or.inl fun y => index_ne_merged_index B j h i hi.1 hi.2 a y
        · exact Or.inr fun y => index_ne_merged_index B j h i' hi.1 hi.2 b y
      have hentry : B.index i a ≠ B.index i' b := fun he' =>
        he (congrArg Sigma.fst (B.indexEquiv.injective he'))
      rw [blockShapeSingleEmbedding_apply_of_not_mem D iₘ A _ _ _ hnot,
        Matrix.one_apply_ne hentry]

variable {r t : ℕ}

/-- The merged-block embedding, in matrices of rank `r + t + 2` in the
source. -/
def adjacentSwapMatrixEmbedding (hr : B.size i₀ = r + 1) (ht : B.size i₁ = t + 1) :
    Langlands.GeneralLinear (r + t + 2) A →* Langlands.GeneralLinear N A :=
  (blockShapeSingleEmbedding D A iₘ).comp
    (GeneralLinear.reindex (finCongr (adjacentSwap_merged_size_eq B j h hr ht))).toMonoidHom

theorem adjacentSwapMatrixEmbedding_mem_unipotent (hr : B.size i₀ = r + 1)
    (ht : B.size i₁ = t + 1) {x : Langlands.GeneralLinear (r + t + 2) A}
    (hx : x ∈ (blockShape r t).unipotentSubgroup A) :
    adjacentSwapMatrixEmbedding B j h hr ht x ∈ B.unipotentSubgroup A := by
  apply blockShapeSingleEmbedding_adjacentSwap_mem_unipotent B j h
  rw [adjacentSwapSourceShape_eq_rankCast B j h hr ht]
  exact CuspidalPairEisenstein.Oneplace.reindex_mem_unipotentSubgroup_rankCast _
    (adjacentSwap_merged_size_eq B j h hr ht) hx

end Ring

section Adelic

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

private theorem adelicEquiv_rankTransport {d e : ℕ} (he : d = e)
    (x : AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F))) :
    adelicEquiv F e (rankTransport F he x) =
      GeneralLinear.reindex (finCongr he) (adelicEquiv F d x) := by
  subst e
  apply Units.ext
  rfl

/-- The restriction on scheme points is evaluation after the
merged-block matrix embedding and the fixed right translation. -/
theorem adjacentSwapRestriction_eq_matrix (hr : B.size i₀ = r + 1)
    (ht : B.size i₁ = t + 1) (φ : AdelicGL F N → ℂ) (k : AdelicGL F N)
    (x : AdelicGL F (r + t + 2)) :
    adjacentSwapRestriction F B j h hr ht (φ ∘ adelicEquiv F N) ((adelicEquiv F N).symm k) x =
      φ (adjacentSwapMatrixEmbedding B j h hr ht x * k) := by
  simp only [adjacentSwapRestriction, Function.comp_apply, map_mul, MulEquiv.apply_symm_apply]
  congr 2
  change adelicEquiv F N ((adelicEquiv F N).symm
    (blockShapeSingleEmbedding D (Adeles F) iₘ (adelicEquiv F _
      (rankTransport F _ ((adelicEquiv F (r + t + 2)).symm x))))) = _
  rw [MulEquiv.apply_symm_apply, adelicEquiv_rankTransport, MulEquiv.apply_symm_apply]
  rfl

end Adelic

end Langlands.Global.GeneralLinearIntertwiningLevi
