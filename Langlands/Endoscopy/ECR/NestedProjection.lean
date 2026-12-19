import Langlands.Endoscopy.ECR.OuterProjection
import Langlands.Representation.Aubert.BinaryProductExactnessProof
import Langlands.Representation.Smooth.FiniteLengthInduction
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof

/-! # Attaching a first factor to a two-block class -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open CategoryTheory GeneralLinear Parabolic Aubert Classification SmoothRep BaseChange MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup OrdinarySelection
open Classification.TwoSupercuspidalPartialDerivatives
open scoped Classical TensorProduct
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (hm : 0 < m)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "G" => GeneralLinear d E.Carrier
local notation "H" => GeneralLinear m E.Carrier
local notation "B" => Shahidi.twoBlocks m d hm hd
local notation "L" => BlockShape.Levi B E.Carrier
local notation "P" => Product d m E.Carrier

/-- Coordinates for the outer pair followed by the middle factor in the nested Levi. -/
def nestedCoordinates : P ≃ₜ* G × L where
  toFun x := (x.1.1,rightCoordinates (E := E) hm hd (x.1.2,x.2))
  invFun y := ((y.1,((rightCoordinates (E := E) hm hd).symm y.2).1),
    ((rightCoordinates (E := E) hm hd).symm y.2).2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := Prod.ext rfl (map_mul (rightCoordinates (E := E) hm hd) (x.1.2,x.2) (y.1.2,y.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (X : Simple.{v,max v w} (GeneralLinear d E.Carrier))
private def attachFunctor (Z : Simple.{v,max v w} G) : SmoothRep.{0,v,max v w} ℂ L ⥤ SmoothRep.{0,v,max v w} ℂ (G × L) :=
  CategoryTheory.Prod.sectR Z.obj (SmoothRep ℂ L) ⋙
  MixedProductTensor.externalFunctor

omit [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
  [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier] in
private theorem attach_exact : PreservesFiniteLengthShortExact (attachFunctor (E := E) hd hm X) := by
  intro A D C f g hA hD hC h
  exact (BinaryProductExactness.tensorModel_exact
    (MixedProductTensor.externalFunctor :
      (SmoothRep.{0,v,max v w} ℂ G × SmoothRep.{0,v,max v w} ℂ L) ⥤ SmoothRep ℂ (G × L))
    (fun Z => LinearEquiv.refl ℂ (Z.1 ⊗[ℂ] Z.2)) (by intros; rfl)).2
    ⟨X.obj,hasFiniteLength_of_isIrreducible X.property.1⟩ ⟨A,hA⟩ ⟨D,hD⟩ ⟨C,hC⟩
    (SmoothRep.hom f) (SmoothRep.hom g) h

private theorem attach_length : PreservesFiniteLength (attachFunctor (E := E) hd hm X) := by
  apply preservesFiniteLength_of_irreducibles _ (attach_exact hd hm X)
  intro Y hY
  have h := CuspidalSupport.irreducibleLeviAdmissibility E 𝒟 _ B Y hY
  exact hasFiniteLength_of_isIrreducible (pair X (⟨Y,hY,h⟩ : Simple.{v,max v w} L)).property.1

/-- Tensor with the first simple factor, placing both outer factors first. -/
def attach : (B).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
    SmoothRep.FiniteLengthGrothendieckGroup.{0,v,max v w} ℂ P :=
  (FiniteLengthGrothendieckGroup.pullback (nestedCoordinates (E := E) hd hm)).comp
    (FiniteLengthGrothendieckGroup.map (attachFunctor (E := E) hd hm X) (attach_length hd hm X) (attach_exact hd hm X))

theorem attach_class (Y : SmoothRep.{0,v,max v w} ℂ L) (hY : Y.HasFiniteLength)
    (h : (SmoothRep.pullback (nestedCoordinates (E := E) hd hm)
      (externalObj (X.obj,Y))).HasFiniteLength) :
    attach hd hm X (ofRepresentation Y hY) = ofRepresentation
      (SmoothRep.pullback (nestedCoordinates (E := E) hd hm) (externalObj (X.obj,Y))) h := by
  rw [attach,LinearMap.comp_apply,map_ofRepresentation]
  exact pullback_ofRepresentation _ _ _ h

private theorem attach_tensor (Y : Simple.{v,max v w} H) (Z : Simple.{v,max v w} G)
    (hW : (FiniteTensor.externalSmoothObject (twoBlockFactors hm hd Y.obj Z.obj)).HasFiniteLength) :
    attach hd hm X (ofRepresentation (FiniteTensor.externalSmoothObject
      (twoBlockFactors hm hd Y.obj Z.obj)) hW) = simpleClass (pair (pair X Z) Y) := by
  let W := FiniteTensor.externalSmoothObject (twoBlockFactors hm hd Y.obj Z.obj)
  let V := SmoothRep.pullback (nestedCoordinates (E := E) hd hm) (externalObj (X.obj,W))
  have hf : V.HasFiniteLength := pullbackFunctor_preservesFiniteLength
    (nestedCoordinates (E := E) hd hm) _ (attach_length hd hm X W hW)
  rw [attach_class hd hm X W hW hf]
  apply ofRepresentation_eq_of_equiv
  let e := (rightTensor hm hd Y Z).some
  let t : X.obj ⊗[ℂ] W ≃ₗ[ℂ] (X.obj ⊗[ℂ] Z.obj) ⊗[ℂ] Y.obj :=
    (TensorProduct.congr (LinearEquiv.refl ℂ X.obj) e.toLinearEquiv).trans
      (TensorProduct.assoc ℂ X.obj Z.obj Y.obj).symm
  refine Representation.Equiv.mk t ?_
  intro g
  apply TensorProduct.ext'
  intro x y
  have ht (z : Z.obj ⊗[ℂ] Y.obj) :
      (TensorProduct.assoc ℂ X.obj Z.obj Y.obj).symm
        (X.obj.representation g.1.1 x ⊗ₜ[ℂ] external Z.obj.representation Y.obj.representation (g.1.2,g.2) z) =
      external (external X.obj.representation Z.obj.representation) Y.obj.representation g
        ((TensorProduct.assoc ℂ X.obj Z.obj Y.obj).symm (x ⊗ₜ[ℂ] z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => rfl
    | add u v hu hv => simp only [map_add,TensorProduct.tmul_add,hu,hv]
  exact (congrArg (fun z => (TensorProduct.assoc ℂ X.obj Z.obj Y.obj).symm
    (X.obj.representation g.1.1 x ⊗ₜ[ℂ] z))
    (e.toIntertwiningMap.isIntertwining _ _ (g.1.2,g.2) y)).trans (ht (e y))

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

include hσ hc ha hi in
/-- Simultaneous projection on a nested tensor is a first-factor test followed
by right projection on the inner two blocks. -/
theorem project_attach (y : (B).FiniteLengthGrothendieckGroup.{w,v} E.Carrier) :
    project (external τ (conjugateDual σ τ)) H (attach hd hm X y) =
      if Nonempty (τ.Equiv X.obj.representation) then
        rightProjection hm hd (conjugateDual σ τ) y else 0 := by
  obtain ⟨had,hir⟩ := conjugateDual_properties (E := E) σ hσ hc τ ha hi hd
  have h := admissibleExternalTensor _ _ _ _ τ (conjugateDual σ τ) ha had
  let f := (project (external τ (conjugateDual σ τ)) H).comp (attach hd hm X)
  let g : (B).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ] Classes.{v,max v w} E m :=
    if Nonempty (τ.Equiv X.obj.representation) then
    rightProjection (E := E) hm hd (conjugateDual σ τ) else 0
  suffices e : f = g by
    exact (LinearMap.congr_fun e y).trans (by unfold g; split <;> rfl)
  apply cut_ext hm hd
  intro Y Z hW
  dsimp only [f,g]
  rw [LinearMap.comp_apply,attach_tensor,project_pair (external τ (conjugateDual σ τ)) h.1 (h.2 hi hir),
    outer_pair_iff σ hσ hc τ ha hi hd]
  by_cases hx : Nonempty (τ.Equiv X.obj.representation)
  · rw [ite_eq_left hx,rightProjection_tensor hm hd Y Z (conjugateDual σ τ) had hir]
    simp only [hx, true_and]
  · rw [ite_eq_right hx,ite_eq_right (fun e => hx e.1)]
    rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
