import Langlands.Global.GeneralLinearResidualDatumPointEvaluation
import Langlands.Global.GeneralLinearResidualDatumWeylOrder
import Langlands.Global.AdelicIntertwiningIdentity

/-! # The standard-family intertwiner for a permutation of the source blocks -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry CuspidalPairEisenstein
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic.DiscreteHeckeIsolation

section Permutation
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
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- Retraction onto the standard Levi for the shape `B`. -/
def datumBlockRetraction : (fam).P J ⟶ (fam).M J :=
  have := (fam).isIso_subgroupMultiplication_levi_radical J
  leviRetraction ((fam).l J) ((fam).iU J) ((fam).isUnipotentRadical J).1.isNormal

omit [NumberField F] in
theorem datumBlockRetraction_spec :
    (fam).l J ≫ datumBlockRetraction F B = 𝟙 ((fam).M J) := by
  have := (fam).isIso_subgroupMultiplication_levi_radical J
  exact levi_comp_leviRetraction _ _ _

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "I'" => blockIndex F n T

/-- Transport from the reordered Levi to the source Levi. The permutation
`w` takes each source block to its target slot. -/
def datumBlockConjugation : (fam).M I' ⟶ (fam).M J :=
  (leviIso F T).hom ≫ (blockLeviIsoOfPermutation 𝕜
    (blockShapeWeight_eq_iff_of_permutedIndices B w.symm)).hom ≫ (leviIso F B).inv

omit [NumberField F] in
theorem datumBlockConjugation_spec :
    IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p I') ((fam).l I')
      (datumBlockNormalizer B F w.symm).val (datumBlockConjugation F B w) := by
  have h := isWeylConjugation_blockPermutation F B w.symm
  refine ⟨by unfold datumBlockConjugation; infer_instance, ?_⟩
  rw [← leviIso_hom_comp F B, ← Category.assoc ((fam).l I'), ← leviIso_hom_comp F T]
  simp only [datumBlockConjugation, Category.assoc, Iso.inv_hom_id_assoc, h.comp_eq]
  rfl

/-- The intertwiner with the canonical block permutation representative.
The target parabolic is allowed to differ from the source. -/
def datumPermutationOperator (φ : AdelicGroupPoints F G → ℂ) (s : Fin B.length → ℂ) :
    AdelicGroupPoints F G → ℂ :=
  (isIwasawaCompact_p F n J).intertwiningOperator (isIwasawaCompact_p F n I')
    ((fam).iU J) ((fam).l J) ((fam).iU I') (datumBlockConjugation F B w)
    (datumBlockRetraction F T) (datumBlockNormalizer B F w.symm).val φ (datumBlockParameter F B s)

theorem datumPermutationParameter (s : Fin B.length → ℂ) :
    weylParameter ((fam).l J) (datumBlockConjugation F B w) (datumBlockRetraction F T)
      (datumBlockParameter F B s) = datumBlockParameter F T (s ∘ w.symm) :=
  weylParameter_datumBlockParameter_permute F B w.symm _ rfl _ _
    (datumBlockConjugation_spec F B w) (datumBlockRetraction_spec F T) s

/-- Arbitrary representatives of the same Weyl class give this operator
on invariant sections. -/
theorem datumPermutationOperator_eq {Q : StandardIndex F G (fam).i (fam).ν} (hQ : I' = Q)
    (u : normalizerPoints (fam).i)
    (hu : (QuotientGroup.mk u : relativeWeylGroup (fam).i) =
      QuotientGroup.mk (datumBlockNormalizer B F w.symm))
    (c : (fam).M Q ⟶ (fam).M J) (ret : (fam).P Q ⟶ (fam).M Q)
    (hc : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p Q) ((fam).l Q) u.val c)
    (hr : (fam).l Q ≫ ret = 𝟙 ((fam).M Q)) (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J)) φ)
    (s : Fin B.length → ℂ) :
    datumPermutationOperator F B w φ s = (isIwasawaCompact_p F n J).intertwiningOperator
      (isIwasawaCompact_p F n Q) ((fam).iU J) ((fam).l J) ((fam).iU Q) c ret u.val φ
      (datumBlockParameter F B s) := by
  let u₀ := datumBlockNormalizer B F w.symm
  have hcent : (u₀⁻¹ * u).val ∈ centralizerPoints (fam).i :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hu.symm)
  have hlevi : (u₀⁻¹ * u).val ∈ standardLeviPoints (fam).i (fam).ν (J).val :=
    centralizerPoints_le_standardLeviPoints (fam).i (fam).ν (J).val hcent
  obtain ⟨m, hm⟩ := ((fam).mem_standardLeviPoints_iff J _).mp hlevi
  have he : u.val = u₀.val * (m ≫ ((fam).l J ≫ (fam).p J).hom.hom) := by
    rw [hm, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  exact funext ((fam).intertwiningOperator_eq_of_eq_mul_levi (isIwasawaCompact_p F n)
    hQ (datumBlockConjugation_spec F B w) hc (datumBlockRetraction_spec F T) hr m he φ hφ _)

omit [NumberField F] in
theorem datumBlockNormalizer_one :
    (QuotientGroup.mk (datumBlockNormalizer B F 1) : relativeWeylGroup (fam).i) = 1 := by
  have he : B.blockPermutation 1 = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨k, y⟩, rfl⟩ := B.indexEquiv.surjective x
    exact B.blockPermutation_index 1 k y
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_subgroupOf.mpr
  apply mem_centralizerPoints_of_weylAction_eq_one F
  change weylAction (diagonalTorus (Fin n) 𝕜) (permNormalizer F (B.blockPermutation 1)) = 1
  rw [weylAction_permNormalizer, he, map_one]

theorem datumPermutationOperator_one (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J)) φ)
    (s : Fin B.length → ℂ) : datumPermutationOperator F B 1 φ s = φ := by
  have hw : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p J) ((fam).l J) 1
      (𝟙 ((fam).M J)) := by
    refine ⟨inferInstance, ?_⟩
    rw [Category.id_comp, ← (G).innerIso_inv_hom, inv_one, (G).innerIso_one_hom, Category.comp_id]
  rw [datumPermutationOperator_eq F B 1 (Q := J) rfl 1 (by
    rw [QuotientGroup.mk_one]; exact (datumBlockNormalizer_one F B).symm)
    _ _ hw (datumBlockRetraction_spec F B) φ hφ s]
  exact funext ((isIwasawaCompact_p F n J).intertwiningOperator_one_self ((fam).iU J)
    ((fam).rootPresentation J) _ (datumBlockRetraction_spec F B) ((fam).isUnipotentRadical J)
    φ (fun x hx => hφ x (Subgroup.mem_sup_left hx)) _)

end Permutation

namespace DatumGramContour
open GeneralLinearGroupPoints
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
local notation "B" => cuspidalDatumShape d hd
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "fam" => family F (a + 1)
local notation "J" => blockIndex F (a + 1) B

/-- The permutation indexed by a Gram term returns to the original
parabolic and gives its pointwise intertwiner at every parameter. -/
theorem datumPermutationOperator_eq_pointIntertwiner
    {φ : AdelicGL F (a + 1) → ℂ}
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J))
      (φ ∘ adelicHomeomorph F (a + 1)))
    (i : Fin C.l) (s : Fin b → ℂ) (p : AdelicGroupPoints F G) :
    datumPermutationOperator F B (C.weylSlot hc i) (φ ∘ adelicHomeomorph F (a + 1)) s p =
      C.pointIntertwiner φ i p s := by
  have ht : (B).permute (C.weylSlot hc i).symm = B := by
    unfold cuspidalDatumShape BlockShape.permute
    congr 1
    exact funext fun j => congrArg Nat.succ (C.weylOrder_size hc i j)
  exact congrFun (datumPermutationOperator_eq F B (C.weylSlot hc i)
    (congrArg (blockIndex F (a + 1)) ht) (C.w i) (C.weylOrder_class hc i)
    (C.c i) (C.ret i) (C.conjugation i) (C.retract i) _ hφ s) p

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
