import Langlands.Endoscopy.Tempered.ExtensionDeterminantStatement
import Langlands.Endoscopy.Tempered.ResidualWhittakerCount
import Langlands.Endoscopy.CoTempered.LeviProductProof

/-! # A common determinant equivalence for the paired Levi extensions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Packet
open scoped Classical TensorProduct

universe u v w i g r o a

namespace ExtensionDeterminant
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)
    {c d : q.Class} (E : (B.group q.residual).model c.val ≃ₗ[ℂ] (B.group q.residual).model d.val)

private abbrev lift := TensorProduct.congr (LinearEquiv.refl ℂ (R.linear.tensor q)) E

/-- At the split orthogonal endpoint of degree zero every determinant vanishes: the
total degree is a sum of the positive dimensions of the good blocks, so there is no
good block and every component vector is zero. -/
private theorem zero_det {b : Key K} (hb : b.G = Index.splitEven 0) (s : A (B.P b).I) :
    (B.P b).family.det s = 0 := by
  have hd := B.degree b
  rw [hb, ECR.Catalog.dimension] at hd
  change _ = 0 at hd
  rw [Multiset.sum_eq_zero_iff] at hd
  have hs : s = 0 := by
    funext j
    have hj : (B.P b).block j ∈ (B.P b).blocks := by
      unfold ECR.Parameter.blocks ECR.Catalog.expand
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
        (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))))
    exact ((B.P b).family.pos j).ne' (hd _ (Multiset.mem_map_of_mem _ hj)) |>.elim
  rw [hs, map_zero]

private theorem inflate (χ : (B.group x).X →* ℂˣ) (δ : (B.group q.residual).X →* ℂˣ)
    (hc : ∀ t : (R.model q).P, (χ t.val : ℂ) = δ ((R.model q).project t).2)
    (hE : ∀ t v, (δ t : ℂ) • E (((B.group q.residual).model c.val).representation t v) =
      ((B.group q.residual).model d.val).representation t (E v))
    (t : (R.model q).P) (v) :
    (χ t.val : ℂ) • lift R q E (R.linear.inducing q c ((R.model q).project t) v) =
      R.linear.inducing q d ((R.model q).project t) (lift R q E v) := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul a b =>
    simp only [lift, GeneralLinear.inducing, Induction.BinaryTensor.external_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, hc, ← hE, TensorProduct.tmul_smul]

private theorem transport (Y : R.linear.Twists q) (w : q.Weyl) (a : (B.P q.residual).family.Full)
    (z t : ℂ) (hc : R.ScalarAt q Y w a c z) (hd : R.ScalarAt q Y w a d (t * z)) (v) :
    (R.extension q w a d).toLinearEquiv (lift R q E v) =
      t • lift R q E ((R.extension q w a c).toLinearEquiv v) := by
  have he : Y.levi w d (lift R q E v) = lift R q E (Y.levi w c v) := by
    induction v using TensorProduct.inductionOn with
    | add b u hb hu => simp only [map_add, hb, hu]
    | tmul b u => simp only [GeneralLinear.Twists.levi, lift, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply]
  change (R.extension q w a d).toLinearMap _ = t • lift R q E ((R.extension q w a c).toLinearMap v)
  unfold Transfers.Operators.ScalarAt at hc hd
  rw [hd, hc, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul]
  exact congrArg ((t * z) • ·) he

end ExtensionDeterminant

open ExtensionDeterminant

set_option maxHeartbeats 2000000 in
theorem extensionDeterminant : ExtensionDeterminantStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x q F Y hz χ y hq hx ht hy hk hf lower hl hθ hzero hres hχ
  constructor
  · intro s
    rw [q.blockInclusion.inclusion_mkQ]
    apply BlockInclusion.det_pad
    intro k
    exact congrArg B.C.dim (q.keeps k)
  intro c
  by_cases hy0 : y.G = Index.splitEven 0
  · have endpt := hzero hy0
    let : Subsingleton (B.group y).X := endpt _ ((B.group_eq y).trans hy0)
    refine ⟨c, LinearEquiv.refl ℂ _, ?_, ?_⟩
    · intro t v
      have hm : ((R.model q).project t).2 ∈ (B.group y).identity := by
        rw [Subsingleton.elim ((R.model q).project t).2 1]
        exact one_mem _
      rw [hχ t, ite_eq_left hm, one_smul]
      rfl
    · intro w s _ a v
      have hs : (B.P y).family.det s = 0 := zero_det hy0 s
      simp only [hs, parityCharacter.map_zero_eq_one, one_smul, LinearEquiv.refl_apply]
  have hty : y.G.Tempered y.ψ := by
    have h := hx.2.mp ht
    rw [q.blocks] at h
    exact hy.2.mpr fun b hb => h b (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
  have he := lower y rfl (q.proper hq).smaller hty
  obtain ⟨_, _, tests, ⟨t, ⟨A⟩⟩, δ, _, hδ, _⟩ := (hres hy0).resolve_left fun h => h.1 hk
  obtain ⟨j, hj⟩ : ∃ j, (B.packet y).toSupport j = c := by
    obtain ⟨j, hj⟩ := c.property
    exact ⟨j, Subtype.ext hj⟩
  subst c
  obtain ⟨T⟩ := ResidualCount.actualTwist B y δ hδ tests t A j
  let E : (B.group y).model ((B.packet y).toSupport j).val ≃ₗ[ℂ]
      (B.group y).model ((B.packet y).toSupport (A.perm j)).val := T.toLinearEquiv
  refine ⟨(B.packet y).toSupport (A.perm j), lift R q E, ?_, ?_⟩
  · refine inflate R q E χ δ (fun t => (hχ t).trans (hδ _).symm) ?_
    intro t v
    rw [← map_smul]
    exact LinearMap.congr_fun (T.toIntertwiningMap.isIntertwining' t) v
  · intro w s M a v
    obtain ⟨ε, hr, ⟨m⟩⟩ := M hy0
    have hp := CoTempered.leviProduct R q F Y hl he
      (fun _ _ h => congrArg (B.packet y).pairing (hf h)) w s ε hr m
    have hs (k : (B.packet y).Occ) : R.ScalarAt q Y w a ((B.packet y).toSupport k)
        (B.sign y k s) := by
      apply F.scalarAt_sign hl hθ he hp (k := k) rfl
      exact fun _ h => congrArg (B.packet y).pairing (hf (congrArg Subtype.val h))
    apply transport R q E Y w a (B.sign y j s) _ (hs j) _ v
    rw [PacketTable.sign, ← A.weight]
    exact hs (A.perm j)

end Langlands.Endoscopy.Tempered
