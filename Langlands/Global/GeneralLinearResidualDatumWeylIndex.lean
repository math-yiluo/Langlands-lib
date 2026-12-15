import Langlands.Global.GeneralLinearStandardParabolicFamily
import Langlands.Global.AdelicCuspidalWeylIndex
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Representation.CuspidalSupport.BlockPermutation

/-! # Self-matching Weyl indices of a block parabolic -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Aubert.General.RationalPointFamily (schemeWeylCharacterAction
  schemeWeylCharacterAction_mk)
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearStandardFamily (family blockIndex)
open Langlands.Geometric (blockIndex_index)

variable {n : ℕ} (B : BlockShape n)

private theorem index_offset (i : Fin B.length) (x : Fin (B.size i)) :
    (B.index i x).val = (∑ k : Fin i.val, B.size (Fin.castLE i.isLt.le k)) + x.val := by
  change (Fin.cast B.sum_eq (finSigmaFinEquiv ⟨i, x⟩)).val = _
  rw [Fin.val_cast, finSigmaFinEquiv_apply]

/-- The order on the internal edges forces an order-preserving bijection on each block. -/
theorem exists_blockPermutation_of_internal_edges (p : Equiv.Perm (Fin n))
    (h : ∀ x y : Fin n, y.val = x.val + 1 → Geometric.blockIndex B x = Geometric.blockIndex B y →
      (p y).val = (p x).val + 1 ∧ Geometric.blockIndex B (p x) = Geometric.blockIndex B (p y)) :
    ∃ σ : Equiv.Perm (Fin B.length), (∀ i, B.size (σ i) = B.size i) ∧
      p = (B.blockPermutation σ).symm := by
  let first (i : Fin B.length) := B.index i ⟨0, B.positive i⟩
  let s (i : Fin B.length) := Geometric.blockIndex B (p (first i))
  have step (i : Fin B.length) (j : ℕ) (hj : j < B.size i) :
      Geometric.blockIndex B (p (B.index i ⟨j, hj⟩)) = s i ∧
      (p (B.index i ⟨j, hj⟩)).val = (p (first i)).val + j := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have hj' := Nat.lt_of_succ_lt hj
      obtain ⟨h₁, h₂⟩ := h (B.index i ⟨j, hj'⟩) (B.index i ⟨j+1, hj⟩)
        (by rw [index_offset, index_offset]; rfl) (by rw [blockIndex_index, blockIndex_index])
      exact ⟨h₂.symm.trans (ih hj').1, h₁.trans (congrArg (· + 1) (ih hj').2)⟩
  have surj (k : Fin B.length) (y : Fin (B.size k)) :
      ∃ (i : Fin B.length) (x : Fin (B.size i)), s i = k ∧ p (B.index i x) = B.index k y := by
    obtain ⟨a, ha⟩ := p.surjective (B.index k y)
    obtain ⟨i, x, rfl⟩ := exists_eq_index B a
    refine ⟨i, x, ?_, ha⟩
    rw [← (step i x.val x.isLt).1, ha, blockIndex_index]
  have hs : Function.Surjective s := by
    intro k
    obtain ⟨i, _, hi, _⟩ := surj k ⟨0, B.positive k⟩
    exact ⟨i, hi⟩
  have hinj := (Finite.injective_iff_surjective).mpr hs
  have surj' (i : Fin B.length) (y : Fin (B.size (s i))) :
      ∃ x, p (B.index i x) = B.index (s i) y := by
    obtain ⟨k, x, hk, hx⟩ := surj (s i) y
    obtain rfl := hinj hk
    exact ⟨x, hx⟩
  have image (i : Fin B.length) (x : Fin (B.size i)) :
      ∃ y : Fin (B.size (s i)), p (B.index i x) = B.index (s i) y := by
    obtain ⟨k, y, hy⟩ := exists_eq_index B (p (B.index i x))
    have he := (step i x.val x.isLt).1
    rw [← hy, blockIndex_index] at he
    subst k
    exact ⟨y, hy.symm⟩
  have start (i : Fin B.length) : p (first i) = first (s i) := by
    obtain ⟨x, hx⟩ := surj' i ⟨0, B.positive (s i)⟩
    obtain ⟨y, hy⟩ := image i ⟨0, B.positive i⟩
    change p (first i) = _ at hy
    have he := (step i x.val x.isLt).2
    rw [hx, hy, index_offset, index_offset] at he
    rw [hy]
    apply congrArg (B.index (s i))
    apply Fin.ext
    dsimp only at he ⊢
    omega
  have position (i : Fin B.length) (x : Fin (B.size i)) (y : Fin (B.size (s i)))
      (hxy : p (B.index i x) = B.index (s i) y) : y.val = x.val := by
    have he := (step i x.val x.isLt).2
    rw [hxy, start, index_offset] at he
    unfold first at he
    rw [index_offset, Nat.add_zero] at he
    exact Nat.add_left_cancel he
  have sizes (i : Fin B.length) : B.size (s i) = B.size i := by
    have h₀ := B.positive i
    have h₁ := B.positive (s i)
    obtain ⟨x, hx⟩ := surj' i ⟨B.size (s i) - 1, by omega⟩
    obtain ⟨y, hy⟩ := image i ⟨B.size i - 1, by omega⟩
    have h₂ := position i x _ hx
    have h₃ := position i _ y hy
    dsimp only at h₂ h₃
    omega
  let σ := Equiv.ofBijective s ⟨hinj, hs⟩
  refine ⟨σ, sizes, ?_⟩
  apply Equiv.ext
  intro a
  obtain ⟨i, x, rfl⟩ := exists_eq_index B a
  obtain ⟨y, hy⟩ := image i x
  have he := position i x y hy
  have hi : B.index i x = (B.permute σ).index i y := by
    apply Fin.ext
    rw [index_offset, index_offset, he]
    exact congrArg (· + x.val) (Finset.sum_congr rfl fun k _ => (sizes _).symm)
  rw [hy, hi]
  exact (B.blockPermutation_symm_index σ i y).symm

variable (F : Type) [Field F] [NumberField F]
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

/-- The canonical normalizer lift of a permutation of the blocks. -/
def datumBlockNormalizer (σ : Equiv.Perm (Fin B.length)) : normalizerPoints (fam).i :=
  permNormalizer F (B.blockPermutation σ)

omit [NumberField F] in
private theorem adjacentRootPair_eq_of_permutationAction {p : Equiv.Perm (Fin n)} {i j : Fin (n - 1)}
    (h : permutationAction (Fin n) F p (simpleRootCharacter F i) = simpleRootCharacter F j) :
    p (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1 ∧
      p (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2 := by
  let e : {u : Fin n × Fin n // u.1 ≠ u.2} :=
    ⟨(p (adjacentRootPair i).val.1, p (adjacentRootPair i).val.2),
      fun h => (adjacentRootPair i).property (p.injective h)⟩
  have he : characterCoordEquiv (Fin n) F
      (permutationAction (Fin n) F p (simpleRootCharacter F i)) = rootCoord e.val := by
    funext k
    rw [characterCoordEquiv_permutationAction]
    simp only [characterCoordEquiv_simpleRootCharacter, rootCoord, Pi.sub_apply,
      Pi.single_apply, e, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [h, characterCoordEquiv_simpleRootCharacter] at he
  have heq : adjacentRootPair j = e := rootCoord_injective he

  exact ⟨(congrArg (fun u => u.val.1) heq).symm, (congrArg (fun u => u.val.2) heq).symm⟩
omit [NumberField F] in
private theorem family_character_faithful :
    Function.Injective (schemeWeylCharacterAction (fam).i) := by
  apply (injective_iff_map_eq_one _).mpr
  intro q hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [schemeWeylCharacterAction_mk] at hq
  exact (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_subgroupOf.mpr
    (mem_centralizerPoints_of_weylAction_eq_one F hq))

omit [NumberField F] in
/-- Every self-matching Weyl class is represented by a size-preserving block permutation. -/
theorem exists_datumBlockNormalizer (j : (fam).LeviMatchingWeylIndex J J) :
    ∃ σ : Equiv.Perm (Fin B.length), (∀ i, B.size (σ i) = B.size i) ∧
      j.val = QuotientGroup.mk (datumBlockNormalizer B F σ) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (j.val⁻¹)
  obtain ⟨p, hp⟩ := exists_permutationAction_eq_weylAction F a
  have hAct : schemeWeylCharacterAction (fam).i j.val⁻¹ = permutationAction (Fin n) F p := by
    rw [← ha, schemeWeylCharacterAction_mk]
    exact hp.symm
  have hRoots := j.property
  rw [hAct] at hRoots
  change permutationAction (Fin n) F p '' blockSimpleRoots F B = blockSimpleRoots F B at hRoots
  have hstep (x y : Fin n) (hy : y.val = x.val + 1)
      (hxy : Geometric.blockIndex B x = Geometric.blockIndex B y) :
      (p y).val = (p x).val + 1 ∧ Geometric.blockIndex B (p x) = Geometric.blockIndex B (p y) := by
    let i : Fin (n - 1) := ⟨x.val, by omega⟩
    have hx : x = (adjacentRootPair i).val.1 := Fin.ext rfl
    have hy' : y = (adjacentRootPair i).val.2 := Fin.ext hy
    rw [hx, hy'] at hxy ⊢
    have hi := (B.mem_uncuts_iff i).mpr ((blockIndex_adjacent_eq_iff B i).mp hxy)
    have hh : permutationAction (Fin n) F p (simpleRootCharacter F i) ∈ blockSimpleRoots F B :=
      hRoots ▸ ⟨simpleRootCharacter F i, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨k, hk, hik⟩ := hh
    obtain ⟨h₁, h₂⟩ := adjacentRootPair_eq_of_permutationAction F hik.symm
    rw [h₁, h₂]
    exact ⟨rfl, (blockIndex_adjacent_eq_iff B k).mpr ((B.mem_uncuts_iff k).mp hk)⟩
  obtain ⟨σ, hs, rfl⟩ := exists_blockPermutation_of_internal_edges B p hstep
  refine ⟨σ, hs, ?_⟩
  apply inv_injective
  apply family_character_faithful F
  rw [hAct, map_inv, schemeWeylCharacterAction_mk]
  change permutationAction (Fin n) F (B.blockPermutation σ)⁻¹ =
    (weylAction (diagonalTorus (Fin n) (CommRingCat.of F)) (permNormalizer F (B.blockPermutation σ)))⁻¹
  rw [weylAction_permNormalizer, map_inv]

end Langlands.Global.GeneralLinearResidual
