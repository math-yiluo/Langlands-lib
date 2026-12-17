import Langlands.Endoscopy.ECR.CutReversal
import Langlands.Representation.Classification.LeftCuspidalDerivative.Core
import Langlands.Representation.Aubert.AdjustedInvolutivityProof

/-! # The left block description of dual support deletion -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Parabolic Aubert Aubert.SupportGrading GeneralLinear Classification SmoothRep OrdinarySelection
open SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleOperator VirtualRepresentation
open scoped Classical TensorProduct
universe v w r

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {R : Type r} [AddCommGroup R] [Module ℂ R]

local notation "𝒟" => ({} : E.TopologicalData)
variable (τ : Representation ℂ (GeneralLinear a E.Carrier) R) (had : IsAdmissible τ) (hi : τ.IsIrreducible)
    {ρ : ({} : E.TopologicalData).CuspidalDatum.{max v w,v}} (hτ : CuspidalRealization ρ τ)

local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "G" => GeneralLinear a E.Carrier
local notation "H" => GeneralLinear b E.Carrier
local notation "A₀" => alternatingOperatorOnLevi E 𝒟 C
local notation "t" => adjustedOperator E 𝒟
local notation "J" => normalizedJacquetK0 E 𝒟 C
local notation "ι" => gradedInclusion E 𝒟

local notation "P" => leftProjection ha hb τ

/-- The left Jacquet derivative on exact classes, retaining a positive rank. -/
def leftJacquet : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} (a+b) E.Carrier →ₗ[ℤ]
    GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} b E.Carrier := (P).comp J

include had hi hτ in
theorem leftProjection_cutTensor (X : Simple.{v,max v w} G) (Y : Simple.{v,max v w} H) :
    P (cutTensor 𝒟 ha hb (simpleClass X ⊗ₜ[ℤ] simpleClass Y)) =
      if (𝒟).supercuspidalSupport X.obj = {ρ} then simpleClass Y else 0 := by
  have hW := hasFiniteLength_of_isIrreducible (LeftCuspidalDerivative.isIrreducible_twoBlock
    E 𝒟 ha hb X.property.1 Y.property.1)
  rw [simpleClass, simpleClass, cutTensor_class 𝒟 ha hb X.obj Y.obj _ _ hW,
    leftProjection_tensor ha hb X Y τ had hi]
  exact if_congr (hτ.equiv_iff X.obj X.property.1) rfl rfl

include had hi hτ in
private theorem leftProjection_adjusted (X : Simple.{v,max v w} G) (Y : Simple.{v,max v w} H) :
    P (cutTensor 𝒟 ha hb (t a (simpleClass X) ⊗ₜ[ℤ] t b (simpleClass Y))) =
      t b (P (cutTensor 𝒟 ha hb (simpleClass X ⊗ₜ[ℤ] simpleClass Y))) := by
  obtain ⟨U,hU,hu⟩ := adjusted_same_support 𝒟 ha X
  obtain ⟨V,hV,_⟩ := adjusted_same_support 𝒟 hb Y
  rw [hU,hV,leftProjection_cutTensor ha hb τ had hi hτ U V,
    leftProjection_cutTensor ha hb τ had hi hτ X Y,hu,apply_ite (t b),map_zero,hV]

include had hi hτ in
private theorem leftProjection_constituent
    (Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)) (hZ : Z.IsIrreducible)
    (W : SmoothRep.{0,v,max v w} ℂ ((C).Levi E.Carrier)) (hW : W.IsIrreducible)
    (hs : IsSubquotient W (((𝒟).normalizedJacquetFunctor C).obj Z)) (hL : W.HasFiniteLength) :
    P (supportSign E 𝒟 (a+b) (irreducibleIsoClass Z hZ) • A₀ (ofRepresentation W hL)) =
      t b (P (ofRepresentation W hL)) := by
  obtain ⟨X,Y,hX,hY,hXa,hYa,⟨i⟩⟩ := leviPair_exists 𝒟 ha hb W hW
  have hp : CutPair 𝒟 ha hb Z X Y := IsSubquotient.of_iso_left i hs
  have hu := hasFiniteLength_of_iso i hL
  have hx := hasFiniteLength_of_isIrreducible hX
  have hy := hasFiniteLength_of_isIrreducible hY
  rw [ofRepresentation_eq_of_equiv hL hu (equivOfIso i), hp.adjusted 𝒟 ha hb hZ hX hY hx hy hu,
    ← cutTensor_class 𝒟 ha hb X Y hx hy hu]
  exact leftProjection_adjusted ha hb τ had hi hτ ⟨X,hX,hXa⟩ ⟨Y,hY,hYa⟩

include had hi hτ in
private theorem leftProjection_sign
    (Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)) (hZ : Z.IsIrreducible) :
    let x := GeneralLinear.finiteLengthClass (a+b) E.Carrier Z (hasFiniteLength_of_isIrreducible hZ)
    P (supportSign E 𝒟 (a+b) (irreducibleIsoClass Z hZ) • A₀ (J x)) = t b (P (J x)) := by
  let s := supportSign E 𝒟 (a+b) (irreducibleIsoClass Z hZ)
  have hL := hasFiniteLength_of_isIrreducible hZ
  have hJ := normalizedJacquetK0_hasFiniteLength E 𝒟 C Z hL
  dsimp only
  rw [normalizedJacquetK0_finiteLengthClass E 𝒟 C Z hL hJ]
  exact agree_on_constituents
    (M := GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} b E.Carrier)
    ((P).comp (s • A₀)) ((t b).comp P) _ hJ (leftProjection_constituent ha hb τ had hi hτ Z hZ)

include had hi hτ in
/-- The adjusted involution intertwines right and left Jacquet derivatives
for a supercuspidal test. -/
theorem adjusted_reversal (x : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} (a+b) E.Carrier) :
    rightProjection hb ha τ (normalizedJacquetK0 E 𝒟 (Shahidi.twoBlocks b a hb ha)
      (moveRank 𝒟 (Nat.add_comm a b) (t (a+b) x))) = t b (leftJacquet ha hb τ x) := by
  induction x using induction_irreducible (T := 𝒟) with
  | h0 => simp
  | hadd x y f g => simp only [map_add,f,g]
  | hneg x f => simp only [map_neg,f]
  | hirr Z hZ =>
    rw [adjustedOperator_irreducible E 𝒟 (a+b) Z hZ, map_smul, map_smul, map_smul,
      projection_reversal, ← map_smul]
    exact leftProjection_sign ha hb τ had hi hτ Z hZ

include had hi hτ in
/-- Aubert-conjugated support deletion on a positive residual rank. -/
theorem dualDeletion_jacquet (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{v,w} E 𝒟) (hl : GradedInductionRingLawsStatement E 𝒟 hx)
    (x : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} (a+b) E.Carrier) :
    dualDeletion E 𝒟 ψ hx hl ρ (ι (a+b) x) = ι b (leftJacquet ha hb τ x) := by
  rw [dualDeletion, LinearMap.comp_apply, LinearMap.comp_apply, gradedAdjustedOperator_homogeneous,
    ← moveRank_inclusion 𝒟 (Nat.add_comm a b), supportDeletion_jacquet hb ha ψ hx hl τ had hi hτ,
    adjusted_reversal ha hb τ had hi hτ, gradedAdjustedOperator_homogeneous,
    adjustedOperator_involutive E 𝒟 b]

end Langlands.Endoscopy.ECR.SymmetricBlocks
