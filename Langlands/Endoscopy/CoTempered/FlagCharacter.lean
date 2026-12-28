import Langlands.Representation.Exponents.NormalizedTemperedSubrepresentation
import Langlands.Representation.Exponents.NormalizedTemperedTwistExponent
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.Twist.SubquotientProof

/-! # The split component character on the selected subrepresentation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support
open GroupScheme Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {M : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom M.X.hom]

local instance characterSpaceTopology : TopologicalSpace (rationalPoints M) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints M)] [NonarchimedeanGroup (rationalPoints M)]
  {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ M) (ha : IsSplitComponent a)
  {H : Type u} [Group H] [TopologicalSpace H] (e : H ≃ₜ* rationalPoints M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints M))
  (ψ : rationalPoints M →* ℂˣ) (ho : IsOpen (ψ.ker : Set (rationalPoints M)))
  (T : SmoothRep.{0,u,v} ℂ H)
  (f : Representation.IntertwiningMap T.representation ((twist ψ σ.representation).comp e.toMonoidHom))

/-- Untwist after pulling the selected member back to the rational Levi. -/
def untwisted := ((SmoothRep.pullbackFunctor e.symm).obj T).twist ψ⁻¹ (isOpen_ker_inv ho)

/-- The same inclusion on vectors embeds the untwisted member into the
full tempered module. -/
def untwistedMap : (untwisted e ψ ho T).representation.IntertwiningMap σ.representation where
  toLinearMap := f.toLinearMap
  isIntertwining' m := by
    apply LinearMap.ext
    intro x
    have h : f (T.representation (e.symm m) x) =
        twist ψ σ.representation (e (e.symm m)) (f x) :=
      LinearMap.congr_fun (f.isIntertwining' (e.symm m)) x
    rw [e.apply_symm_apply] at h
    change f (((ψ m)⁻¹ : ℂˣ).val • T.representation (e.symm m) x) = σ.representation m (f x)
    rw [map_smul, h]
    change ((ψ m)⁻¹ : ℂˣ).val • (ψ m : ℂ) • σ.representation m (f x) = _
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The selected character has the inducing real part even if the whole
tempered representation is reducible. -/
def selectedCharacter (hM : IsConnectedReductive M)
    (hσ : IsNormalizedExponentTempered hM σ) (hi : T.IsIrreducible) (hf : Function.Injective f)
    (ho : IsOpen (ψ.ker : Set (rationalPoints M))) :
    {χ : rationalPoints A.toGrp →* ℂˣ //
      (∀ t x, T.representation (e.symm (rationalPoints.map a t)) x = (χ t : ℂ) • x) ∧
      Plancherel.SplitTorus.normalizedRealPart ha.isCentralSplitTorus.1.1 χ =
        Plancherel.SplitTorus.normalizedRealPart ha.isCentralSplitTorus.1.1
          (ψ.comp (rationalPoints.map a))} := by
  let D := untwisted e ψ ho T
  have hD : IsNormalizedExponentTempered hM D :=
    hσ.of_injective_intertwining (untwistedMap e σ ψ ho T f) hf
  have hirr : D.IsIrreducible := (isIrreducible_twist_iff ψ⁻¹
    ((SmoothRep.pullbackFunctor e.symm).obj T).representation).mpr
      ((isIrreducible_comp_continuousMulEquiv_iff T.representation e.symm).mpr hi)
  let χ := normalizedTemperedTwistSplitCharacter hM a ha D hD hirr ψ
  refine ⟨χ.val, ?_, χ.property.2⟩
  intro t x
  let m := rationalPoints.map a t
  have h : (ψ m : ℂ) • ((ψ m)⁻¹ : ℂˣ).val • T.representation (e.symm m) x =
      (χ.val t : ℂ) • x := χ.property.1 t x
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at h
  exact h

end Langlands.Endoscopy.CoTempered.MainDiagram.Support
