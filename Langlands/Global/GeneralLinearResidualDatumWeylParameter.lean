import Langlands.Global.GeneralLinearResidualDatumWeylIndex
import Langlands.Global.GeneralLinearBlockWeylParameters
import Langlands.Global.GeneralLinearStandardFamilyBlockCharacters
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicFullSourceWeylCellParameters

/-! # Block determinant coordinates of Weyl parameters in the standard family -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry CuspidalPairEisenstein
open AdelicBlockScalarSections

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

/-- The block determinant parameter carried to the standard parabolic family. -/
def datumBlockParameter (s : Fin B.length → ℂ) : ComplexCharacterParameter F ((fam).P J) :=
  parameterRestrict (parabolicIso F B).hom (determinantParameter F B s)

omit [NumberField F] in
theorem datumBlockParameter_eq_sum (s : Fin B.length → ℂ) :
    datumBlockParameter F B s = ∑ i, s i ⊗ₜ[ℤ] blockCharacter F B i := by
  rw [datumBlockParameter, determinantParameter, map_sum]
  rfl

omit [NumberField F] in
private theorem leviIso_inclusion : (leviIso F B).hom ≫ blockLeviInclusion F B =
    (fam).l J ≫ (parabolicIso F B).hom := by
  let e := blockParabolicHom (Fin n) 𝕜 (blockShapeWeight B)
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let : Mono e := (Grp.forget _).mono_of_mono_map (f := e) (by change Mono e.hom.hom; infer_instance)
  apply (cancel_mono e).mp
  simp only [e, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]

omit [NumberField F] in
private theorem levi_limit :
    blockLeviInclusion F B ≫ blockLimitHom (Fin n) 𝕜 (blockShapeWeight B) = 𝟙 _ := by
  have hl : blockLeviInclusion F B = blockLeviToParabolic (Fin n) 𝕜 (blockShapeWeight B) := by
    apply (isRepresentedBy_blockParabolic (Fin n) 𝕜 (blockShapeWeight B)).hom_ext
    rw [blockLeviInclusion_comp, blockLeviToParabolic_comp]
  rw [hl]
  exact blockLeviToParabolic_comp_blockLimitHom _ _ _

variable (σ : Equiv.Perm (Fin B.length))
local notation "C" => B.permute σ
local notation "I'" => blockIndex F n C
local notation "c₀" => Iso.hom (blockLeviIsoOfPermutation 𝕜
  (blockShapeWeight_eq_iff_of_permutedIndices B σ))
local notation "π₀" => blockLimitHom (Fin n) 𝕜 (blockShapeWeight C)

/-- Transport along an arbitrary representative of a block permutation, with target
shape obtained by reordering the source. -/
theorem weylParameter_datumBlockParameter_permute (w : normalizerPoints (fam).i)
    (hw : (QuotientGroup.mk w : relativeWeylGroup (fam).i) = QuotientGroup.mk (datumBlockNormalizer B F σ))
    (c : (fam).M I' ⟶ (fam).M J) (ret : (fam).P I' ⟶ (fam).M I')
    (hc : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p I') ((fam).l I') w.val c)
    (hr : (fam).l I' ≫ ret = 𝟙 ((fam).M I')) (s : Fin B.length → ℂ) :
    weylParameter ((fam).l J) c ret (datumBlockParameter F B s) =
      datumBlockParameter F C (fun i => s (σ i)) := by
  let c' := (leviIso F C).hom ≫ c₀ ≫ (leviIso F B).inv
  let r' := (parabolicIso F C).hom ≫ π₀ ≫ (leviIso F C).inv
  have hc' : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p I') ((fam).l I')
      (datumBlockNormalizer B F σ).val c' := by
    have h := isWeylConjugation_blockPermutation F B σ
    refine ⟨by dsimp only [c']; infer_instance, ?_⟩
    rw [← leviIso_hom_comp F B, ← Category.assoc ((fam).l I'), ← leviIso_hom_comp F C]
    simp only [c', Category.assoc, Iso.inv_hom_id_assoc, h.comp_eq]
    rfl
  have hr' : (fam).l I' ≫ r' = 𝟙 ((fam).M I') := by
    unfold r'
    rw [← Category.assoc, ← leviIso_inclusion F C]
    simp only [Category.assoc, ← Category.assoc (blockLeviInclusion F C) π₀,
      levi_limit F C, Category.id_comp, Iso.hom_inv_id]
  have heq : weylParameter (F := F) ((fam).l J) c ret = weylParameter ((fam).l J) c' r' := by
    apply (fam).weylParameter_eq_of_chamberEmbedding_eq
    intro lam
    rw [(fam).chamberEmbedding_weylParameter w hr hc,
      (fam).chamberEmbedding_weylParameter (datumBlockNormalizer B F σ) hr' hc', hw]
  have hI : (leviIso F B).inv ≫ (fam).l J ≫ (parabolicIso F B).hom = blockLeviInclusion F B := by
    rw [← leviIso_inclusion F B]
    exact Iso.inv_hom_id_assoc (leviIso F B) _
  have hW : r' ≫ c' ≫ (fam).l J ≫ (parabolicIso F B).hom =
      (parabolicIso F C).hom ≫ π₀ ≫ c₀ ≫ blockLeviInclusion F B := by
    simp only [r', c', Category.assoc, Iso.inv_hom_id_assoc, hI]
  rw [heq, datumBlockParameter, datumBlockParameter,
    ← blockPermutationWeylParameter_determinantParameter F B σ s]
  exact weylParameter_parameterRestrict_eq (blockLeviInclusion F B) c₀ π₀ ((fam).l J) c' r'
    (parabolicIso F B).hom (parabolicIso F C).hom hW _

private theorem weylParameter_datumBlockParameter_of_eq (D : BlockShape n)
    (hD : C = D) (hl : D.length = B.length) (w : normalizerPoints (fam).i)
    (hw : (QuotientGroup.mk w : relativeWeylGroup (fam).i) = QuotientGroup.mk (datumBlockNormalizer B F σ))
    (c : (fam).M (blockIndex F n D) ⟶ (fam).M J)
    (ret : (fam).P (blockIndex F n D) ⟶ (fam).M (blockIndex F n D))
    (hc : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p (blockIndex F n D))
      ((fam).l (blockIndex F n D)) w.val c)
    (hr : (fam).l (blockIndex F n D) ≫ ret = 𝟙 ((fam).M (blockIndex F n D))) (s : Fin B.length → ℂ) :
    weylParameter ((fam).l J) c ret (datumBlockParameter F B s) =
      datumBlockParameter F D (fun i => s (σ (Fin.cast hl i))) := by
  subst D
  exact weylParameter_datumBlockParameter_permute F B σ w hw c ret hc hr s

/-- A representative of a self-matching Weyl class permutes the exponents by a single
size-preserving permutation, uniformly for all parameters and compatible Levi maps. -/
theorem exists_permutation_weylParameter_datumBlockParameter (w : normalizerPoints (fam).i)
    (hw : ∃ j : (fam).LeviMatchingWeylIndex J J, j.val = QuotientGroup.mk w) :
    ∃ τ : Equiv.Perm (Fin B.length), (∀ i, B.size (τ i) = B.size i) ∧
      ∀ (c : (fam).M J ⟶ (fam).M J) (ret : (fam).P J ⟶ (fam).M J),
      IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p J) ((fam).l J) w.val c →
      (fam).l J ≫ ret = 𝟙 ((fam).M J) → ∀ s : Fin B.length → ℂ,
      weylParameter ((fam).l J) c ret (datumBlockParameter F B s) =
        datumBlockParameter F B (s ∘ τ) := by
  obtain ⟨j, hj⟩ := hw
  obtain ⟨τ, hτ, he⟩ := exists_datumBlockNormalizer B F j
  have hB : B.permute τ = B := by
    cases B
    unfold BlockShape.permute
    congr 1
    exact funext hτ
  exact ⟨τ, hτ, fun c ret hc hr s => weylParameter_datumBlockParameter_of_eq F B τ B hB rfl w
    (hj.symm.trans he) c ret hc hr s⟩

end Langlands.Global.GeneralLinearResidual
