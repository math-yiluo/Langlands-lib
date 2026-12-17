import Langlands.Endoscopy.ECR.RightBlock
import Langlands.Endoscopy.ECR.SegmentEndpoints
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport

/-! # Ordinary selection on the two-block Levi -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SupportGrading Parabolic GeneralLinear Classification SmoothRep OrdinarySelection
open SmoothRep.FiniteLengthGrothendieckGroup MixedProductTensor
open Classification.TwoSupercuspidalPartialDerivatives Classification.TwoSupercuspidalTopDerivatives
open scoped Classical TensorProduct
universe v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {a b : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}

private theorem modelSupport {T : E.TopologicalData} {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    ∀ (A : SupercuspidalRep.{v,max v w} (F := E.Carrier) (n := n)),
    T.supercuspidalSupport A.obj = { (⟨n,hn,A.isoClass⟩ : T.CuspidalDatum.{max v w,v}) } := by
  let := T.topology
  intro A
  exact supercuspidalSupport_eq A.property.1 (supercuspidal_singleton_support T hn A)

variable [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (ha : 0 < a) (hb : 0 < b)
    {R : Type r} [AddCommGroup R] [Module ℂ R]

local notation "𝒟" => ({} : E.TopologicalData)
local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "e" => Shahidi.twoBlockLeviContinuousEquiv ha hb E.Carrier
local notation "G" => GeneralLinear a E.Carrier
local notation "H" => GeneralLinear b E.Carrier

set_option maxHeartbeats 450000 in
theorem CuspidalRealization.equiv_iff {ρ : (𝒟).CuspidalDatum.{max v w,v}}
    {τ : Representation ℂ H R} (hτ : CuspidalRealization ρ τ)
    (Y : SmoothRep.{0,v,max v w} ℂ H) (hY : Y.IsIrreducible) :
    Nonempty (τ.Equiv Y.representation) ↔ (𝒟).supercuspidalSupport Y = {ρ} := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨A,hA,rfl,f⟩ := hτ
    change A.isoClass = ρ.cls at hA
    have j : A.obj.representation.Equiv Y.representation := f.trans g
    have he := supercuspidalSupport_eq_of_iso (T := 𝒟) (π := A.obj) (π' := Y)
      A.property.1 hY (SmoothRep.mkIso (A := A.obj) (B := Y) j)
    rw [← he, modelSupport (T := 𝒟) ρ.rank_pos A, hA]
  · intro h
    have hy := isSupercuspidalSupport_supercuspidalSupport' (T := 𝒟) Y hY
    rw [h] at hy
    let B : SupercuspidalRep.{v,max v w} (F := E.Carrier) (n := b) :=
      ⟨Y,hY,(𝒟).isSupercuspidal_of_isSupercuspidalSupport_singleton hy⟩
    have hc := modelSupport (T := 𝒟) (hτ.rank ▸ ρ.rank_pos : 0 < b) B
    change (𝒟).supercuspidalSupport Y = _ at hc
    rw [h,Multiset.singleton_inj] at hc
    rw [hc] at hτ
    exact hτ.unique ⟨B,rfl,rfl,Representation.Equiv.refl _⟩

/-- Product coordinates with the right block first. -/
def rightCoordinates : H × G ≃ₜ* (C).Levi E.Carrier :=
  (show H × G ≃ₜ* G × H from
    { MulEquiv.prodComm with
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }).trans (e).symm

/-- Project to the specified right factor and retain the left factor. -/
def rightProjection (τ : Representation ℂ H R) :
    (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} a E.Carrier :=
  (project τ G).comp (FiniteLengthGrothendieckGroup.pullback (rightCoordinates (E := E) ha hb))

/-- Project to the specified left factor and retain the right factor. -/
def leftProjection (τ : Representation ℂ G R) :
    (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} b E.Carrier :=
  (project τ H).comp (FiniteLengthGrothendieckGroup.pullback (e).symm)

theorem rightTensor
    (X : Simple.{v,max v w} G) (Y : Simple.{v,max v w} H)
    : Nonempty ((SmoothRep.pullback (rightCoordinates (E := E) ha hb)
      (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj))).representation.Equiv
    (pair Y X).obj.representation) := by
  obtain ⟨j⟩ := nonempty_twoBlockTensor_equiv 𝒟 ha hb X.obj Y.obj
  refine ⟨Representation.Equiv.mk (j.toLinearEquiv.trans (TensorProduct.comm ℂ X.obj Y.obj)) ?_⟩
  intro g
  apply LinearMap.ext
  intro z
  refine (congrArg (TensorProduct.comm ℂ X.obj Y.obj)
    (j.toIntertwiningMap.isIntertwining _ _ (g.2,g.1) z)).trans ?_
  suffices h : ∀ x : X.obj ⊗[ℂ] Y.obj, TensorProduct.comm ℂ X.obj Y.obj
      (external X.obj.representation Y.obj.representation (g.2,g.1) x) =
      external Y.obj.representation X.obj.representation g (TensorProduct.comm ℂ X.obj Y.obj x) from h (j z)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul u v => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

theorem rightProjection_tensor
    (X : Simple.{v,max v w} G) (Y : Simple.{v,max v w} H)
    (τ : Representation ℂ H R) (had : IsAdmissible τ) (hi : τ.IsIrreducible)
    (hW : (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj)).HasFiniteLength) :
    rightProjection ha hb τ
      (ofRepresentation (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj)) hW) =
      if Nonempty (τ.Equiv Y.obj.representation) then simpleClass X else 0 := by
  have hf := pullbackFunctor_preservesFiniteLength (rightCoordinates (E := E) ha hb) _ hW
  rw [rightProjection,LinearMap.comp_apply,pullback_ofRepresentation _ _ _ hf]
  refine (congrArg (project τ G) (ofRepresentation_eq_of_equiv hf
    (hasFiniteLength_of_isIrreducible (pair Y X).property.1)
      (rightTensor ha hb X Y).some)).trans ?_
  exact project_pair τ had hi Y X

theorem leftProjection_tensor
    (X : Simple.{v,max v w} G) (Y : Simple.{v,max v w} H)
    (τ : Representation ℂ G R) (had : IsAdmissible τ) (hi : τ.IsIrreducible)
    (hW : (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj)).HasFiniteLength) :
    leftProjection ha hb τ
      (ofRepresentation (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj)) hW) =
      if Nonempty (τ.Equiv X.obj.representation) then simpleClass Y else 0 := by
  have hf := pullbackFunctor_preservesFiniteLength (e).symm _ hW
  have j : (SmoothRep.pullback (e).symm
      (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj))).representation.Equiv
      (pair X Y).obj.representation :=
    (nonempty_twoBlockTensor_equiv 𝒟 ha hb X.obj Y.obj).some
  rw [leftProjection,LinearMap.comp_apply,pullback_ofRepresentation _ _ _ hf]
  refine (congrArg (project τ H) (ofRepresentation_eq_of_equiv hf
    (hasFiniteLength_of_isIrreducible (pair X Y).property.1) j)).trans ?_
  exact project_pair τ had hi X Y

theorem rightProjection_rule (τ : Representation ℂ H R) (had : IsAdmissible τ) (hi : τ.IsIrreducible)
    {ρ : (𝒟).CuspidalDatum.{max v w,v}} (hτ : CuspidalRealization ρ τ) :
    RightBlockRule 𝒟 ha hb ρ (rightProjection ha hb τ) := by
  intro A B hA hB hAa hBa _ _ hW hL
  have he := rightProjection_tensor ha hb ⟨A,hA,hAa⟩ ⟨B,hB,hBa⟩ τ had hi hW
  exact he.trans (if_congr (hτ.equiv_iff B hB) rfl rfl)

/-- The support deletion attached to an actual cuspidal representation is
ordinary selection on the right block of the normalized Jacquet class. -/
theorem supportDeletion_jacquet (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{v,w} E 𝒟) (hl : GradedInductionRingLawsStatement E 𝒟 hx)
    (τ : Representation ℂ H R) (had : IsAdmissible τ) (hi : τ.IsIrreducible)
    {ρ : (𝒟).CuspidalDatum.{max v w,v}} (hτ : CuspidalRealization ρ τ) (x) :
    supportDeletion E 𝒟 ψ hx hl ρ (gradedInclusion E 𝒟 (a+b) x) =
      gradedInclusion E 𝒟 a (rightProjection ha hb τ (normalizedJacquetK0 E 𝒟 C x)) :=
  RightBlockRule.apply 𝒟 ψ hx hl ha hb ρ (rightProjection ha hb τ)
    (rightProjection_rule ha hb τ had hi hτ) hτ.rank x

end Langlands.Endoscopy.ECR.SymmetricBlocks
