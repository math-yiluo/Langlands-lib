import Langlands.Endoscopy.GenericIntertwining.BlockHolomorphicEntry
import Langlands.Representation.NormalizedIntertwining.CocycleLeviOpposite

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance inverseCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
local notation "P₀" => standard F B
local notation "Q₀" => LeviParabolic.toParabolic (blockTarget F B w)
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s
local notation "A₁" => permutedShape B (w⁻¹ * w)
local notation "π''" => permutedBlocks (w⁻¹ * w) π
local notation "spp" s => permutedParameter (w⁻¹ * w) s

theorem toPermuted_fromPermuted (s : Fin B.length → ℂ) (y : induced T₀ A₀ π' (sp s)) :
    toPermuted π w s (fromPermuted π w s y) = source F A₀ π' (sp s) y := by
  let a := (forwardTransport F B w).conjugator.left (τ s)
  let b := reindex F B w π s
  let x := source F A₀ π' (sp s) y
  change (standard F A₀).map b (a (a.symm ((standard F A₀).map b.symm x))) = x
  rw [Representation.Equiv.apply_symm_apply, Parabolic.map_map_symm]

theorem fromPermuted_bijective (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (w : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    Function.Bijective (fromPermuted π w s) := by
  let a := (forwardTransport F B w).conjugator.left (leviAction F B π s)
  let b := reindex F B w π s
  have h : Function.Bijective ((standard F (permutedShape B w)).map b.symm) :=
    Function.bijective_iff_has_inverse.mpr ⟨(standard F (permutedShape B w)).map b,
      (standard F (permutedShape B w)).map_map_symm b,
      (standard F (permutedShape B w)).map_map_symm b.symm⟩
  exact a.symm.toLinearEquiv.bijective.comp (h.comp
    (source F (permutedShape B w) (permutedBlocks w π) (permutedParameter w s)).toLinearEquiv.bijective)

variable (π) in
/-- Undo a permutation equal to the identity, retaining the indexed target. -/
def undoPermutation (s : Fin B.length → ℂ) {a : Equiv.Perm (Fin B.length)} (ha : a = 1) :
    ((standard F (permutedShape B a)).ind (leviAction F (permutedShape B a)
      (permutedBlocks a π) (permutedParameter a s))).IntertwiningMap ((P₀).ind (τ s)) := by
  subst a
  exact Representation.IntertwiningMap.id _

theorem undoPermutation_source (s : Fin B.length → ℂ) {a : Equiv.Perm (Fin B.length)} (ha : a = 1)
    (y : induced T₀ (permutedShape B a) (permutedBlocks a π) (permutedParameter a s)) :
    undoPermutation π s ha (source F (permutedShape B a) (permutedBlocks a π)
      (permutedParameter a s) y) = source F B π s (inducedIdentityInv π s ha y) := by
  subst a
  rfl

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))

variable (π w) in
/-- Return using the inverse permutation's corrected operator in its own
common-Levi model and the canonical identification of the final blocks. -/
def regularReturn (s : Fin B.length → ℂ) :
    ((Q₀).ind (τ s)).IntertwiningMap ((P₀).ind (τ s)) :=
  (undoPermutation π s (inv_mul_cancel w)).comp ((toPermuted π' w⁻¹ (sp s)).comp
    ((Y.regularDirect (sp s)).comp (toPermuted π w s)))

theorem regularDirect_apply (f : (P₀).sections (τ 0)) :
    X.regularDirect 0 f = fromPermuted π w 0 (X.jacquetValue ((source F B π 0).symm f)) := by
  rw [regularDirect_zero]
  rfl

theorem toPermuted_regularDirect (f : (P₀).sections (τ 0)) :
    toPermuted π w 0 (X.regularDirect 0 f) =
      source F A₀ π' (sp 0) (X.jacquetValue ((source F B π 0).symm f)) := by
  rw [regularDirect_apply, toPermuted_fromPermuted]

theorem regularReturn_apply (g : (Q₀).sections (τ 0)) :
    regularReturn π w Y 0 g = source F B π 0 (inducedIdentityInv π 0 (inv_mul_cancel w)
      (Y.jacquetValue ((source F A₀ π' 0).symm (toPermuted π w 0 g)))) := by
  change undoPermutation π 0 (inv_mul_cancel w)
    (toPermuted π' w⁻¹ 0 (Y.regularDirect 0 (toPermuted π w 0 g))) = _
  erw [Y.toPermuted_regularDirect]
  exact undoPermutation_source 0 (inv_mul_cancel w) _

theorem jacquetValue_one (hw : w = 1) : X.jacquetValue = inducedIdentity π 0 hw := by
  subst w
  have hr : X.residual = 1 := by simp [residual, permutationInversions_id_eq_empty]
  rw [jacquetValue, hr, one_smul, RationalFamily.value,
    normalized_num_of_eq_one ψ ν π rfl X.R X.presentation.normalized,
    smul_smul, inv_mul_cancel₀ X.presentation.regular, one_smul]

variable (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

theorem regularDirect_bijective : Function.Bijective (X.regularDirect 0) := by
  have h := (fromPermuted_bijective π w 0).comp
    ((X.jacquetValue_bijective hπ).comp (source F B π 0).symm.toLinearEquiv.bijective)
  rw [show ⇑(X.regularDirect 0) = _ from funext X.regularDirect_apply]
  exact h

theorem jacquetValue_inverse (f : induced T₀ B π 0) :
    inducedIdentityInv π 0 (inv_mul_cancel w) (Y.jacquetValue (X.jacquetValue f)) = f := by
  obtain ⟨Z, _⟩ := exists_of_tempered.{u,v} ν (w⁻¹ * w) hπ
  have he := (X.jacquetValue_mul Y Z hπ).symm.trans (Z.jacquetValue_one (inv_mul_cancel w))
  exact (congrArg (inducedIdentityInv π 0 (inv_mul_cancel w))
    (congrArg (fun L => L f) he)).trans (inducedIdentityInv_inducedIdentity π 0 (inv_mul_cancel w) f)

theorem regularReturn_left : Function.LeftInverse (regularReturn π w Y 0) (X.regularDirect 0) := by
  intro f
  let g := (source F B π 0).symm f
  let e := source F A₀ π' (sp 0)
  have h : e.symm (toPermuted π w 0 (X.regularDirect 0 f)) = X.jacquetValue g :=
    (congrArg e.symm (X.toPermuted_regularDirect f)).trans (e.symm_apply_apply _)
  have hi := (congrArg (inducedIdentityInv π 0 (inv_mul_cancel w))
    (congrArg Y.jacquetValue h)).trans (X.jacquetValue_inverse Y hπ g)
  exact (regularReturn_apply (π := π) (w := w) Y (X.regularDirect 0 f)).trans
    ((congrArg (source F B π 0) hi).trans ((source F B π 0).apply_symm_apply f))

theorem regularReturn_right : Function.RightInverse (regularReturn π w Y 0) (X.regularDirect 0) :=
  (X.regularReturn_left Y hπ).rightInverse_of_surjective (X.regularDirect_bijective hπ).2

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
