import Langlands.Endoscopy.ECR.NestedProjection
import Langlands.Endoscopy.ECR.NestedJacquet
import Langlands.Representation.Parabolic.RefinedTensorOccurrences
import Langlands.Representation.Aubert.WholeShape

/-! # The normalized Jacquet operator on an outer pair of factors -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open CategoryTheory GeneralLinear Geometric Parabolic Aubert Classification SmoothRep MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup OrdinarySelection BaseChange
open Classification.TwoSupercuspidalPartialDerivatives
open scoped Classical TensorProduct
universe u v w r

variable {d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

local notation "𝒟" => ({} : E.TopologicalData)

/-- Refined restriction of a tensor class in product coordinates. The output
length proof is obtained via the actual normalized comparison isomorphism. -/
theorem refined_tensor_class {n : ℕ} (C : BlockShape n) (S : BlockRefinement C)
    (A : ∀ i, SmoothRep.{0,v,max v w} ℂ (GeneralLinear (C.size i) E.Carrier))
    (hA : (FiniteTensor.externalSmoothObject A).HasFiniteLength) :
    ∃ h, FiniteLengthGrothendieckGroup.pullback (refinedLeviEquivContinuous E.Carrier C S)
      (normalizedRefinedJacquetK0 E 𝒟 C S (ofRepresentation (FiniteTensor.externalSmoothObject A) hA)) =
      ofRepresentation (FiniteTensor.externalSmoothObject
        (fun i => ((𝒟).normalizedJacquetFunctor (S i)).obj (A i))) h := by
  let e := refinedLeviEquivContinuous E.Carrier C S
  let W := FiniteTensor.externalSmoothObject A
  let V := FiniteTensor.externalSmoothObject (fun i => ((𝒟).normalizedJacquetFunctor (S i)).obj (A i))
  have hR := (normalizedRefinedFiniteLengthExactness.{v,max v w} E 𝒟).2.1 n C S W hA
  have hP := pullbackFunctor_preservesFiniteLength e _ hR
  let j := (pullbackFunctor e).mapIso (refinedJacquetExternalIso 𝒟 C S A) ≪≫
    pullbackSymmIso e.symm V
  have hV := hasFiniteLength_of_iso j hP
  refine ⟨hV,?_⟩
  change FiniteLengthGrothendieckGroup.pullback e (normalizedRefinedJacquetK0 E 𝒟 C S
    (C.finiteLengthClass E.Carrier W hA)) = _
  rw [normalizedRefinedJacquetK0_finiteLengthClass E 𝒟 C S W hA hR,
    pullback_ofRepresentation e _ _ hP]
  exact ofRepresentation_eq_of_equiv _ _ (equivOfIso j)

private def splitPairIso {U G : Type v} [Group U] [TopologicalSpace U] [Group G]
    [TopologicalSpace G] {L : Fin 2 → Type v} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    (D : ∀ i, SmoothRep.{0,v,w} ℂ (L i)) (X : SmoothRep.{0,v,w} ℂ G)
    (f : U ≃ₜ* (∀ i, L i)) (g : U ≃ₜ* G × L 1) (e : D 0 ≃ₗ[ℂ] X)
    (he : ∀ u x, e ((D 0).representation (f u 0) x) = X.representation (g u).1 (e x))
    (h : ∀ u, f u 1 = (g u).2) :
    SmoothRep.pullback f (FiniteTensor.externalSmoothObject D) ≅
      SmoothRep.pullback g (externalObj (X,D 1)) := by
  let j := Shahidi.pairSplit (R := ℂ) (fun i => (D i : Type w))
  let t := TensorProduct.congr e (LinearEquiv.refl ℂ (D 1))
  refine SmoothRep.mkIso (Representation.Equiv.mk (j.trans t) ?_)
  intro u
  apply LinearMap.ext
  intro x
  refine (congrArg t (Shahidi.pairSplit_external (fun i => (D i).representation) (f u) x)).trans ?_
  have ht (z : D 0 ⊗[ℂ] D 1) :
      t (TensorProduct.map ((D 0).representation (f u 0)) ((D 1).representation (f u 1)) z) =
      external X.representation (D 1).representation (g u) (t z) := by
    rw [h]
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => exact congrArg (fun v => v ⊗ₜ[ℂ] (D 1).representation (g u).2 b) (he u a)
  exact ht (j x)

variable (hd : 0 < d) (hm : 0 < m)
local notation "hb" => Nat.add_pos_left hm d
local notation "B" => Shahidi.twoBlocks m d hm hd
local notation "C" => Shahidi.twoBlocks d (m+d) hd hb
local notation "S" => leftRefinement d m d hd hm hd
variable (X : Simple.{v,max v w} (GeneralLinear d E.Carrier))
    (Y : Simple.{v,max v w} (GeneralLinear (m+d) E.Carrier))
local notation "A" => twoBlockFactors hd hb X.obj Y.obj
local notation "J" => CategoryTheory.Functor.obj (PadicField.TopologicalData.normalizedJacquetFunctor 𝒟 B) Y.obj

set_option maxHeartbeats 600000 in
/-- The first block is left whole. The inverse one-block Levi parametrization
recovers its original action, including normalization. -/
def splitTensorIso :
    SmoothRep.pullback (splitCoordinates (E := E) hd hm)
      (FiniteTensor.externalSmoothObject (fun i => ((𝒟).normalizedJacquetFunctor (S i)).obj (A i))) ≅
    SmoothRep.pullback (nestedCoordinates (E := E) hd hm) (externalObj (X.obj,J)) := by
  let D := fun i => ((𝒟).normalizedJacquetFunctor (S i)).obj (A i)
  let e := singleBlockJacquetEquiv E 𝒟 (S 0) rfl X.obj.representation
  exact splitPairIso (L := fun i => (S i).Levi E.Carrier) D X.obj
    (splitCoordinates (E := E) hd hm) (nestedCoordinates (E := E) hd hm) e.toLinearEquiv
    (fun g x => e.toIntertwiningMap.isIntertwining _ _ g.1.1 x) (fun _ => rfl)

set_option maxHeartbeats 600000 in
theorem nestedJacquet_tensor (hW : (FiniteTensor.externalSmoothObject A).HasFiniteLength) :
    nestedJacquet hd hm (ofRepresentation (FiniteTensor.externalSmoothObject A) hW) =
    attach hd hm X (normalizedJacquetK0 E 𝒟 B (simpleClass Y)) := by
  obtain ⟨hV,h⟩ := refined_tensor_class (E := E) C S A hW
  have hP := pullbackFunctor_preservesFiniteLength (splitCoordinates (E := E) hd hm) _ hV
  let j := splitTensorIso hd hm X Y
  have hQ := hasFiniteLength_of_iso j hP
  have hY := hasFiniteLength_of_isIrreducible Y.property.1
  have hJ := normalizedJacquetK0_hasFiniteLength E 𝒟 B Y.obj hY
  change _ = attach hd hm X (normalizedJacquetK0 E 𝒟 B (GeneralLinear.finiteLengthClass
    (m+d) E.Carrier Y.obj hY))
  rw [nestedJacquet,LinearMap.comp_apply,pullback_trans,LinearMap.comp_apply,h,
    pullback_ofRepresentation _ _ _ hP,normalizedJacquetK0_finiteLengthClass E 𝒟 B Y.obj hY hJ]
  exact (ofRepresentation_eq_of_equiv hP hQ (equivOfIso j)).trans (attach_class hd hm X J hJ hQ).symm

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

local notation "Ω" => external τ (conjugateDual σ τ)

include hσ hc ha hi in
theorem project_nested (x : (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier) :
    project Ω (GeneralLinear m E.Carrier) (nestedJacquet hd hm x) =
      rightProjection hm hd (conjugateDual σ τ) (normalizedJacquetK0 E 𝒟 B
        (leftProjection hd hb τ x)) := by
  let f := (project Ω (GeneralLinear m E.Carrier)).comp (nestedJacquet (E := E) hd hm)
  let g := (rightProjection hm hd (conjugateDual σ τ)).comp
    ((normalizedJacquetK0 E 𝒟 B).comp (leftProjection hd hb τ))
  refine LinearMap.congr_fun (cut_ext hd hb f g ?_) x
  intro X' Y' hW
  dsimp only [f,g,LinearMap.comp_apply]
  rw [nestedJacquet_tensor hd hm X' Y' hW, project_attach hd hm X' σ hσ hc τ ha hi,
    leftProjection_tensor hd hb X' Y' τ ha hi hW]
  split <;> simp only [map_zero]

include hm hσ hc ha hi in
/-- Two successive endpoint selections compute the ordinary symmetric
Jacquet derivative in positive middle rank. -/
theorem pairedLoss_positive (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{v,w} E 𝒟) (hl : GradedInductionRingLawsStatement E 𝒟 hx)
    {Δ : (𝒟).Segment.{max v w,v}} (he : Endpoints (E := E) σ τ Δ)
    (x : Classes.{v,max v w} E (d+m+d)) :
    pairedLoss E 𝒟 ψ hx hl Δ (gradedInclusion E 𝒟 (d+m+d) x) =
      gradedInclusion E 𝒟 m (ordinaryDerivative (E := E) σ τ hd m x) := by
  obtain ⟨⟨h₁⟩,⟨h₂⟩⟩ := he
  obtain ⟨had,hir⟩ := conjugateDual_properties (E := E) σ hσ hc τ ha hi hd
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ k =>
    rw [pairedLoss,LinearMap.comp_apply,← moveRank_inclusion 𝒟 (Nat.add_assoc d (k+1) d) x]
    rw [dualDeletion_jacquet hd (Nat.add_pos_left hm d) τ ha hi h₁ ψ hx hl,
      supportDeletion_jacquet hm hd ψ hx hl (conjugateDual σ τ) had hir h₂]
    rw [ordinaryDerivative_eq (E := E) σ τ hd x,outerProjection,LinearMap.comp_apply,nestedJacquet_eq (m := k + 1) hd k x,
      project_nested hd hm σ hσ hc τ ha hi]
    rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
