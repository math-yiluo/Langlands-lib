import Langlands.Endoscopy.ECR.TerminalLoss

/-! # Simultaneous projection and the case of no middle block -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear Parabolic Aubert Classification SmoothRep BaseChange MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup OrdinarySelection
open Classification.TwoSupercuspidalPartialDerivatives
open scoped Classical TensorProduct
universe u v w r s

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "Ω" => external τ (conjugateDual σ τ)
local notation "G" => GeneralLinear d E.Carrier

/-- Test equality on products of simple admissible factors of a two-block Levi. -/
theorem cut_ext {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Type s} [AddCommGroup M]
    (f g : (Shahidi.twoBlocks a b ha hb).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ] M)
    (h : ∀ (X : Simple.{v,max v w} (GeneralLinear a E.Carrier))
        (Y : Simple.{v,max v w} (GeneralLinear b E.Carrier)) hW,
      let W := FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X.obj Y.obj)
      f (ofRepresentation W hW) = g (ofRepresentation W hW)) : f = g := by
  apply hom_ext_object ℂ ((Shahidi.twoBlocks a b ha hb).Levi E.Carrier)
  intro A
  apply agree_on_constituents f g A.val A.property
  intro W hW _ hL
  obtain ⟨X,Y,hX,hY,hXa,hYa,⟨i⟩⟩ := leviPair_exists 𝒟 ha hb W hW
  have hu := hasFiniteLength_of_iso i hL
  rw [ofRepresentation_eq_of_equiv hL hu (equivOfIso i)]
  exact h ⟨X,hX,hXa⟩ ⟨Y,hY,hYa⟩ hu

/-- Projection on the two prescribed outer factors, in the coordinates of the Levi. -/
def outerProjection (m : ℕ) : (blocks hd m).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
    Classes.{v,max v w} E m :=
  (project Ω _).comp (FiniteLengthGrothendieckGroup.pullback (continuousCoordinates hd E.Carrier m).symm)

theorem ordinaryDerivative_eq (x : Classes.{v,max v w} E (d+m+d)) :
    ordinaryDerivative (E := E) σ τ hd m x = outerProjection (E := E) σ τ hd m
      (normalizedJacquetK0 E 𝒟 (blocks hd m) x) := rfl

omit [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier] in
include hσ hc ha hi in
theorem conjugateDual_properties (hd : 0 < d) : IsAdmissible (conjugateDual σ τ) ∧
    Representation.IsIrreducible (conjugateDual σ τ) := by
  let a := glTwistContinuous σ d hσ hc
  let e := pinnedDualEquiv σ hσ τ hd ha hi
  exact ⟨isAdmissible_of_equiv e (isAdmissible_comp_continuousMulEquiv τ a ha),
    CyclicExtraction.irreducible_of_equiv e ((isIrreducible_comp_continuousMulEquiv_iff τ a).mpr hi)⟩

omit [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier] in
include hσ hc ha hi hd in
theorem outer_pair_iff (X Y : Simple.{v,max v w} G) :
    Nonempty ((Ω).Equiv (pair X Y).obj.representation) ↔ Nonempty (τ.Equiv X.obj.representation) ∧
      Nonempty (Representation.Equiv (conjugateDual σ τ) Y.obj.representation) := by
  constructor
  · obtain ⟨h₁,h₂⟩ := conjugateDual_properties (E := E) σ hσ hc τ ha hi hd
    exact admissibleProductFactorUniqueness _ _ _ _ _ _ τ (conjugateDual σ τ)
      X.obj.representation Y.obj.representation ha hi h₁ h₂ X.property.2 X.property.1
      Y.property.2 Y.property.1
  · rintro ⟨⟨e⟩,⟨f⟩⟩
    refine ⟨Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv) ?_⟩
    intro g
    apply TensorProduct.ext'
    intro x y
    exact congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (e.toIntertwiningMap.isIntertwining _ _ g.1 x)
      (f.toIntertwiningMap.isIntertwining _ _ g.2 y)

local notation "Z" => GeneralLinear 0 E.Carrier

private theorem emptyTensor (X Y : Simple.{v,max v w} G) :
    Nonempty ((external (pair X Y).obj.representation ((𝒟).binaryProductUnit.{v,max v w}).representation).Equiv
      (SmoothRep.pullback (continuousCoordinates hd E.Carrier 0).symm
        (FiniteTensor.externalSmoothObject (twoBlockFactors hd hd X.obj Y.obj))).representation) := by
  have j : (SmoothRep.pullback (Shahidi.twoBlockLeviContinuousEquiv hd hd E.Carrier).symm
      (FiniteTensor.externalSmoothObject (twoBlockFactors hd hd X.obj Y.obj))).representation.Equiv
      (pair X Y).obj.representation := (nonempty_twoBlockTensor_equiv 𝒟 hd hd X.obj Y.obj).some
  let e := BinaryTensor.firstFactorUnitEquiv.{v,max v w,max v w} (pair X Y).obj.representation
  exact ⟨BinaryTensor.compEquiv (e.trans j.symm) (MonoidHom.fst (G × G) Z)⟩

include hσ hc ha hi in
private theorem outerProjection_empty_tensor (X Y : Simple.{v,max v w} G)
    (hW : (FiniteTensor.externalSmoothObject (twoBlockFactors hd hd X.obj Y.obj)).HasFiniteLength) :
    outerProjection (E := E) σ τ hd 0
      (ofRepresentation (FiniteTensor.externalSmoothObject (twoBlockFactors hd hd X.obj Y.obj)) hW) =
    if Nonempty (τ.Equiv X.obj.representation) ∧
      Nonempty (Representation.Equiv (conjugateDual σ τ) Y.obj.representation)
    then ofRepresentation ((𝒟).binaryProductUnit.{v,max v w}) (binaryProductUnit_hasFiniteLength E 𝒟) else 0 := by
  have hu : ((𝒟).binaryProductUnit.{v,max v w}).IsIrreducible :=
    ExactFunctorIrreducibility.isIrreducible_of_finrank_eq_one _
      (𝒟).finrank_binaryProductUnit
  have hX := LeftCuspidalDerivative.isIrreducible_twoBlock E 𝒟 hd hd X.property.1 Y.property.1
  have hf := pullbackFunctor_preservesFiniteLength (continuousCoordinates hd E.Carrier 0).symm _ hW
  obtain ⟨h₁,h₂⟩ := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  rw [outerProjection,LinearMap.comp_apply,pullback_ofRepresentation _ _ _ hf]
  refine (project_tensor Ω (B := ((𝒟).binaryProductUnit.{v,max v w})) (σ := (pair X Y).obj.representation)
    (emptyTensor (E := E) hd X Y).some h₁ h₂
    ((isIrreducible_comp_continuousMulEquiv_iff _ (continuousCoordinates hd E.Carrier 0).symm).mpr hX)
    hf (pair X Y).property.1 hu
    (binaryProductUnit_hasFiniteLength E 𝒟)).trans ?_
  exact if_congr (outer_pair_iff (E := E) σ hσ hc τ ha hi hd X Y) rfl rfl

variable (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{v,w} E ({} : E.TopologicalData))
    (hl : GradedInductionRingLawsStatement E ({} : E.TopologicalData) hx)

include hσ hc ha hi in
theorem outerProjection_zero {ρ : (𝒟).CuspidalDatum.{max v w,v}}
    (hρ : CuspidalRealization ρ (conjugateDual σ τ)) :
    outerProjection (E := E) σ τ hd 0 = (lossAt 𝒟 ψ hx hl ρ d 0).comp (leftProjection hd hd τ) := by
  refine cut_ext (E := E) hd hd _ _ ?_
  intro X Y hW
  dsimp only
  rw [outerProjection_empty_tensor σ hσ hc τ ha hi hd X Y hW, LinearMap.comp_apply,
    leftProjection_tensor hd hd X Y τ ha hi hW]
  by_cases h : Nonempty (τ.Equiv X.obj.representation)
  · rw [ite_eq_left h,simpleClass,lossAt_terminal 𝒟 ψ hx hl ρ hρ.rank Y.obj Y.property.1]
    exact if_congr ((and_iff_right h).trans (hρ.equiv_iff Y.obj Y.property.1)) rfl rfl
  · rw [ite_eq_right h,map_zero,ite_eq_right (fun e => h e.1)]

include hσ hc ha hi in
/-- The symmetric ordinary derivative is the pair of support losses when the
outer blocks use all of the ambient rank. -/
theorem pairedLoss_terminal {Δ : (𝒟).Segment.{max v w,v}} (he : Endpoints (E := E) σ τ Δ)
    (x : Classes.{v,max v w} E (d+d)) :
    pairedLoss E 𝒟 ψ hx hl Δ (gradedInclusion E 𝒟 (d+d) x) =
      gradedInclusion E 𝒟 0 (ordinaryDerivative (E := E) σ τ hd 0 x) := by
  obtain ⟨⟨h₁⟩,⟨h₂⟩⟩ := he
  rw [pairedLoss,LinearMap.comp_apply,dualDeletion_jacquet hd hd τ ha hi h₁ ψ hx hl,
    ordinaryDerivative_eq,outerProjection_zero σ hσ hc τ ha hi hd ψ hx hl h₂,
    LinearMap.comp_apply,lossAt_inclusion 𝒟 ψ hx hl Δ.base (show d - Δ.base.rank = 0 by
      rw [h₂.rank,Nat.sub_self])]
  rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
