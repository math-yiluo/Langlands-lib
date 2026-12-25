import Langlands.Stabilization.Global.BlockEvaluation

/-! # The stable and transferred orbital products in common coordinates -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G} {A : FamilySystem.{u,i,r} D L a} {e : A.E}
  {τ : HeckeData.Symmetries F G}

private theorem prod_blocks (S : Finset (FinitePlace F)) (f : Block F → ℂ) :
    (∏ i : transferBlocks S, f i.val) = f none * ∏ p ∈ S, f (some p) := by
  rw [← Finset.attach_eq_univ, Finset.prod_attach, transferBlocks, Finset.prod_insert (by simp),
    Finset.prod_image (Set.injOn_of_injective (Option.some_injective _))]

namespace FamilySystem.BlockRealization.Indices
variable {B : A.BlockRealization e τ} (R : B.Indices) {S : Finset (FinitePlace F)}
    (h : R.Evaluates S)

include h

private theorem units (p : FinitePlace F) (hp : p ∉ S) :
    R.productRows.sourceUnit p = R.productRows.stableUnit p := by
  have hE : some p ∉ B.E := by
    intro he
    apply hp
    simpa [transferBlocks] using B.exceptional S h.bound he
  exact funext fun j => (B.inputs.unit (some p) hE (R.atBlock j (some p))).symm

private theorem outside (j : A.Regular e) :
    HasProd (fun p : {p // p ∉ S} => R.productRows.stableUnit p.val j)
      (∏' p : {p // p ∉ S}, R.productRows.stableUnit p.val j) := by
  apply Multipliable.hasProd
  apply multipliable_of_hasFiniteMulSupport
  exact (h.normalized j).preimage (Set.injOn_of_injective Subtype.val_injective)

private theorem factors : R.productRows.Factors B.M B.N S := by
  constructor
  · intro f w t hf j
    have ho := R.outside h j
    have hu : (fun p : {p // p ∉ S} => R.productRows.sourceUnit p.val j) =
        (fun p : {p // p ∉ S} => R.productRows.stableUnit p.val j) := by
      funext p
      rw [R.units h p.val p.property]
    refine ⟨∏' p : {p // p ∉ S}, R.productRows.stableUnit p.val j, ?_, ?_⟩
    · rw [hu]
      exact ho
    let x := B.source.factors w t
    choose y hy using fun i => B.inputs.existsMatches i (x i)
    let V := transferBlocks S
    let Y : B.Y.At V := PiTensorProduct.tprod ℂ (fun i : V => y i.val)
    have hm : B.matrix.Matches (B.source.tensor (B.exceptional S h.bound) w t)
        (B.Y.includeAt ⟨V,B.exceptional S h.bound⟩ Y) :=
      B.matrix.matches_includeAt (V := ⟨V,B.exceptional S h.bound⟩)
        (B.matrix.matchesAt_tprod (fun i => hy i.val))
    have hp : B.Y.orbitalAt V (fun i => (R.atBlock j i.val).val) Y =
        R.productRows.joint.transfer w j *
          ∏ p ∈ S, (R.productRows.place p).transfer (t p) j := by
      unfold Y
      rw [B.Y.orbitalAt_tprod]
      refine Eq.trans (Finset.prod_congr rfl (fun i _ => hy i.val (R.atBlock j i.val))) ?_
      exact prod_blocks S (fun i => (B.matrix.atPlace i).row (R.atBlock j i) (x i))
    rw [B.source_eq S h.bound f w t hf, ← (B.inputs.matches_iff _ _).mp hm,
      h.formula j Y, hp, ← mul_assoc]
    rfl
  · intro g w t hg j
    refine ⟨_, R.outside h j, ?_⟩
    rw [B.target_eq S h.bound g w t hg, HeckeData.BlockMaps.tensor,
      h.formula, B.Y.orbitalAt_tprod]
    have hp := prod_blocks S (fun i => (B.Y.atPlace i).orbital (R.atBlock j i).val
      (B.target.factors w t i))
    rw [hp, ← mul_assoc]
    rfl

end FamilySystem.BlockRealization.Indices

theorem blockEvaluation : BlockEvaluationStatement.{u,i,r} := by
  intro F _ _ G _ W _ _ L a D A τ
  constructor
  · intro e B R S h
    exact ⟨R.factors h, R.units h⟩
  intro S U P h d
  obtain ⟨B, R, hM, hN, hR, h⟩ := h d
  exact ⟨B.M, B.N, R.productRows, hM, hN, hR, R.factors h, R.units h⟩

end Langlands.Stabilization.Global
