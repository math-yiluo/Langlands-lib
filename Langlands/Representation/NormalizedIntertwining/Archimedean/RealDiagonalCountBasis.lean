import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountFlow

/-! # A paired weight basis for each space of fixed exterior counts -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive HarishChandraPair Langlands.GeneralLinear
open LeviTensor TranslationFrame Module
open private countEmbedding from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountFlow
open private TranslationFrame.actEquiv from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrame
open private negativeWeightSum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights
open private exteriorOccurrences from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Integral weights obeying the occurrence constraints for the two counts. -/
def RealDiagonalWeightBounds {l : ℕ} (m : ℕ) (c : ℕ × ℕ) (w : Fin l → ℝ) : Prop :=
  (∀ j, ∃ k : ℤ, w j = k) ∧ (∀ j, -(m : ℝ) ≤ w j ∧ w j ≤ m) ∧
    negativeWeightSum w ≤ c.2 ∧ (∑ j, w j) = (c.1 : ℝ) - c.2

/-- A finite weight basis in the specified paired coordinates, with bounds on
all weights determined by the exterior counts. -/
def RealDiagonalWeightBasis {l : ℕ} (σ : Equiv.Perm (Fin l)) (hσ : Function.Involutive σ)
    (C : ModuleRep.{0,0,0} (glReal l).harishChandraPair) (m : ℕ) (c : ℕ × ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (b : Basis I ℂ C.Space) (w : I → Fin l → ℝ),
    ∀ x, RealDiagonalWeightBounds m c (w x) ∧ ∀ z : Fin l → ℂ,
      C.lieAction (translationDiagonalLie σ hσ z) (b x) = (∑ j, (w x j : ℂ) * z j) • b x

variable {N : ℕ} (B : BlockShape N) (i : Fin B.length) (u : TranslationFrame N) (d m : ℕ) (c : ℕ × ℕ)
local notation "W" => realDiagonalCountSpace B i u d m c
local notation "J" => {x : TranslationTensorIndex N d m // realDiagonalCounts B i x = c}

private theorem count_basis :
    ∃ b : Basis J ℂ ↥(W), ∀ x, (W).subtype (b x) = realDiagonalBasis u d m x.val := by
  let a := realDiagonalBasis u d m
  let f : J → _ := fun x => a x.val
  have hf : LinearIndependent ℂ f := a.linearIndependent.comp _ Subtype.val_injective
  have he : Submodule.span ℂ (Set.range f) = W := by
    unfold realDiagonalCountSpace
    congr 1
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨(Basis.span hf).map (LinearEquiv.ofEq _ _ he),fun x => ?_⟩
  rw [Basis.map_apply,Basis.span_apply]
  rfl

private theorem countEmbedding_nonzero (g : Langlands.GeneralLinear (B.size i) ℂ) (x y : Fin N)
    (h : countEmbedding B i g x y ≠ 0) : B.coordinateBlock x = B.coordinateBlock y := by
  obtain ⟨⟨a,v⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨b,w⟩,rfl⟩ := B.indexEquiv.surjective y
  change B.coordinateBlock (B.index a v) = B.coordinateBlock (B.index b w)
  rw [coordinateBlock_index,coordinateBlock_index]
  exact Classical.byContradiction fun hab => h (B.leviEmbedding_apply_ne ℂ (Pi.mulSingle i g) v w hab)

private theorem count_transport (g : Langlands.GeneralLinear (B.size i) ℂ) :
    ∃ e : ↥(W) ≃ₗ[ℂ] ↥(W), ∀ x, (W).subtype (e x) =
      u.chart d m (translationTensorRep N d m (countEmbedding B i g) ((u.chart d m).symm x.val)) := by
  let a := u.chart d m
  let e := a.symm.trans ((TranslationFrame.actEquiv d m (countEmbedding B i g)).trans a)
  have he : ∀ x ∈ W, e.toLinearMap x ∈ W := realDiagonalCountSpace_complex B i u d m c _
    (countEmbedding_nonzero B i g) (by rw [← map_inv]; exact countEmbedding_nonzero B i _)
  let f := e.toLinearMap.restrict he
  have hf : Function.Injective f := fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h))
  exact ⟨LinearEquiv.ofInjectiveEndo f hf, fun _ => rfl⟩

variable (σ : Equiv.Perm (Fin (B.size i))) (hσ : Function.Involutive σ)
local notation "C" => realDiagonalCountModule B i u d m c

/-- Every fixed-count module has a bounded integral weight basis in each paired frame. -/
def RealDiagonalCountBasisStatement : Prop := RealDiagonalWeightBasis σ hσ C m c

theorem realDiagonalCountBasis : RealDiagonalCountBasisStatement B i u d m c σ hσ := by
  classical
  obtain ⟨b,hb⟩ := count_basis B i u d m c
  obtain ⟨e,he⟩ := count_transport B i u d m c (blockPairedBasisUnit σ hσ)
  have hv (x : J) : (W).subtype (b.map e x) = realDiagonalPairedVector B i u d m σ hσ x.val := by
    rw [Basis.map_apply,he]
    have hx : (b x).val = u.chart d m (translationTensorBasis N d m x.val) := by
      simpa only [realDiagonalBasis,Basis.map_apply,Submodule.subtype_apply] using hb x
    rw [hx,LinearEquiv.symm_apply_apply]; rfl
  refine ⟨J, inferInstance, b.map e, fun x j => translationIndexWeight x.val (B.index i j),fun x => ?_⟩
  refine ⟨⟨?_,realDiagonalCountWeights B i c x.val x.property⟩,fun z => ?_⟩
  · intro j
    let k := B.index i j
    refine ⟨(∑ a, if k ∈ (x.val a).1.val then (1 : ℤ) else 0) -
      (∑ a, if k ∈ (x.val a).2.val then (1 : ℤ) else 0),?_⟩
    simp [translationIndexWeight,exteriorTranslationWeight,exteriorOccurrences,k]
  · apply (W).subtype_injective
    rw [← realDiagonalCountModule_action B i u d m c,map_smul,hv,realDiagonalCountAction B i u d m σ hσ]

#check RealDiagonalWeightBasis
#check RealDiagonalCountBasisStatement
end Langlands.NormalizedIntertwining.Archimedean
