import Langlands.Endoscopy.TwistedAubert.CoarseOrbits
import Langlands.Endoscopy.TwistedAubert.RowDirection
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralTwist
import Langlands.Representation.Aubert.RefinementCuts

/-! # The row weight on a symmetric coarse parabolic -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric NormalizedIntertwining TwistedGL
open scoped NNReal

universe u v
variable {n r : ℕ} {B M C : BlockShape n} {P : PairSizes n r}
  {σ : Equiv.Perm (Fin B.length)} {L : ColumnOrbits B σ P}
  {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "T" => F.canonicalTopologicalData

namespace ColumnOrbits

theorem Isolates.reflected_label (hi : L.Isolates M) (hM : M.reverse = M)
    (x : RowAssignment B C) (hx : ∀ i, x.val (σ i) = (x.val i).rev) (a : Fin n) :
    x.val (blockIndex B a.rev) = (x.val (blockIndex B a)).rev := by
  obtain ⟨(⟨i,b⟩|j),ha⟩ := L.index.surjective (blockIndex B a)
  · rw [hi i b a a.rev ha.symm (RowOrbits.block_rev hM a), ← ha, ← L.pair, hx]
  obtain ⟨(⟨i,b⟩|k),ha'⟩ := L.index.surjective (blockIndex B a.rev)
  · have h := hi i b a.rev a ha'.symm (by rw [RowOrbits.block_rev hM,Fin.rev_rev])
    rw [h,← ha',← L.pair,hx,Fin.rev_rev]
  have hj := hx (L.index (.inr j))
  have hk := hx (L.index (.inr k))
  rw [L.fixed,ha] at hj
  rw [L.fixed,ha'] at hk
  apply Fin.ext
  have hj' := congrArg Fin.val hj
  have hk' := congrArg Fin.val hk
  rw [Fin.val_rev] at hj' hk' ⊢
  omega

/-- The row line pulls back from a parameter on the symmetric coarse blocks.
Reversal negates that parameter. -/
theorem Isolates.coarse_parameter (hi : L.Isolates M) (hM : M.reverse = M)
    (hc : M.cuts ⊆ B.cuts) (x : RowAssignment B C)
    (hx : ∀ i, x.val (σ i) = (x.val i).rev) (z : ℂ) :
    ∃ d : Fin M.length → ℂ, (∀ i, d i.rev = -d i) ∧
      ∀ g : GeneralLinear n F.Carrier, iwasawaTwist T B (z • x.direction) g =
        iwasawaTwist T M d g := by
  let a := fun i => M.index i ⟨0,M.positive i⟩
  let d := fun i => z * x.direction (blockIndex B (a i))
  have hd (b : Fin n) : d (blockIndex M b) = z * x.direction (blockIndex B b) := by
    have e := hi.fixed_label hM x hx b (a (blockIndex M b)) (blockIndex_index _ _ _)
    simp only [d,RowAssignment.direction,e]
  refine ⟨d,?_,?_⟩
  · intro i
    have h := hd (a i).rev
    rw [RowOrbits.block_rev hM,show blockIndex M (a i) = i from blockIndex_index _ _ _] at h
    rw [h]
    simp only [d,RowAssignment.direction,hi.reflected_label hM x hx,Fin.rev_rev,
      ← mul_neg,neg_sub]
  · intro g
    obtain ⟨S,rfl⟩ := Aubert.exists_refinement_of_cuts_subset M B hc
    have e : z • x.direction = fun b => d ((M.flattenBlockEquiv S).symm b).1 := by
      funext b
      obtain ⟨⟨j,k⟩,rfl⟩ := (M.flattenBlockEquiv S).surjective b
      rw [Equiv.symm_apply_apply]
      have t := hd (M.index j ((S j).index k ⟨0,(S j).positive k⟩))
      erw [blockIndex_index,M.index_index_eq_flatten S ⟨j,k⟩,blockIndex_index] at t
      exact t.symm
    rw [e]
    exact iwasawaTwist_refinement S (M.flattenBlockEquiv S)
      (fun a => (M.flatten_size_flattenBlockEquiv S a).symm)
      (fun i j b => M.index_index_eq_flatten S ⟨i,j⟩ b) d g

end ColumnOrbits

section Twist
variable {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
    (hc : c * c = 1) (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)

private theorem reverse_projection (B : BlockShape n) (x : B.parabolic F.Carrier)
    (y : B.reverse.parabolic F.Carrier) (hy : y.val = glTwist c n hc x.val) (i : Fin B.length) :
    B.reverse.leviProjection F.Carrier y i =
      glTwist c (B.size i.rev) hc (B.leviProjection F.Carrier x i.rev) := by
  apply Units.ext
  ext a b
  erw [B.reverse.leviProjection_apply F.Carrier y i a b, hy, glTwist_entry, glTwist_entry,
    rev_index_reverse,rev_index_reverse,B.reverse.val_index_eq_blockOffset,
    B.reverse.val_index_eq_blockOffset]
  have h := congrArg (fun m : B.Levi F.Carrier => m i.rev b.rev a.rev)
    ((B.leviProjection F.Carrier).map_inv x)
  have hs (l r s : ℕ) : (-1 : F.Carrier) ^ (l + r) * (-1) ^ (l + s) =
      (-1) ^ r * (-1) ^ s := by
    rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hs]
  exact congrArg (fun z => (-1 : F.Carrier) ^ a.val * (-1) ^ b.val * c z) h

include hcont

private theorem power_reverse (t : ℂ) (g : GeneralLinear n F.Carrier) :
    (T).determinantComplexPower n (-t) (glTwist c n hc g) = (T).determinantComplexPower n t g := by
  let := (T).topology
  let := (T).valuativeRel
  let := (T).localField
  have hi : Continuous c.toRingEquiv.symm := by
    have he : (c.toRingEquiv.symm : F.Carrier → F.Carrier) = c := by
      funext x
      apply c.injective
      exact (c.apply_symm_apply x).trans
        (congrArg (fun e : F.Carrier ≃ₐ[K] F.Carrier => e x) hc).symm
    rw [he]
    exact hcont
  have hn : (T).determinantNorm n (BaseChange.entrywiseAut c n g) = (T).determinantNorm n g := by
    rw [← Units.val_inj, ← NNReal.coe_inj, (T).determinantNorm_coe, (T).determinantNorm_coe]
    change (T).normalizedAbs ↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map c.toRingEquiv.toRingHom g)) = (T).normalizedAbs _
    rw [Matrix.GeneralLinearGroup.map_det, ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs,
      ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact LocalField.residueNormalizedAbsoluteValue_map c.toRingEquiv hcont hi _
  have he : (T).determinantComplexPower n t (glTwist c n hc g) =
      (T).determinantComplexPower n t g⁻¹ := by
    apply Units.ext
    rw [(T).determinantComplexPower_apply, (T).determinantComplexPower_apply,
      glTwist_apply,map_mul,map_mul,map_inv,(T).determinantNorm_inverseTranspose,
      hn,mul_comm _ (((T).determinantNorm n g)⁻¹),mul_assoc,mul_inv_cancel,mul_one,map_inv]
  rw [(T).determinantComplexPower_neg, MonoidHom.inv_apply, he, map_inv, inv_inv]

theorem iwasawaTwist_reverse (B : BlockShape n) (d : Fin B.length → ℂ)
    (g : GeneralLinear n F.Carrier) :
    iwasawaTwist T B.reverse (thetaParameter d) (glTwist c n hc g) =
      iwasawaTwist T B d g := by
  obtain ⟨a,ha,k,hk,rfl⟩ := exists_parabolic_mul_maximalCompact T B g
  let x : B.parabolic F.Carrier := ⟨a,ha⟩
  have hb : glTwist c n hc a ∈ B.reverse.parabolic F.Carrier := by
    rw [← glTwist_map_parabolic c hc B]
    exact ⟨a,ha,rfl⟩
  let y : B.reverse.parabolic F.Carrier := ⟨_,hb⟩
  erw [map_mul, iwasawaTwist_mul _ y (glTwist_mem_maximalCompact F c hc hcont hk),
    iwasawaTwist_mul _ x hk]
  change (∏ i : Fin B.length, (T).determinantComplexPower (B.size i.rev) (-d i.rev)
    (B.reverse.leviProjection F.Carrier y i)) =
    ∏ i, (T).determinantComplexPower (B.size i) (d i) (B.leviProjection F.Carrier x i)
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  rw [reverse_projection F c hc B x y rfl i,power_reverse F c hc hcont]
  rfl

theorem iwasawaTwist_fixed (hM : M.reverse = M) (d : Fin M.length → ℂ)
    (hd : ∀ i, d i.rev = -d i) (g : GeneralLinear n F.Carrier) :
    iwasawaTwist T M d (glTwist c n hc g) = iwasawaTwist T M d g := by
  have he : thetaParameter d = d := by funext i; rw [thetaParameter,hd,neg_neg]
  have eq (B : BlockShape n) (hb : M.reverse = B) (d' : Fin B.length → ℂ) (h : HEq d d') :
      iwasawaTwist T B d' (glTwist c n hc g) = iwasawaTwist T M d g := by
    subst B
    cases h
    exact (congrArg (fun t => iwasawaTwist T M.reverse t (glTwist c n hc g)) he.symm).trans
      (iwasawaTwist_reverse F c hc hcont M d g)
  exact eq M hM d HEq.rfl

end Twist
end Langlands.Endoscopy.TwistedAubert
