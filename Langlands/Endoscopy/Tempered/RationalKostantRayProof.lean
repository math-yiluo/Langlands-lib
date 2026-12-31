import Langlands.Endoscopy.Tempered.RationalKostantRayStatement
import Langlands.Endoscopy.Tempered.KostantContractionProof
import Langlands.Endoscopy.Weighted.PinnedRadicalProof
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Geometry.Building.MoyPrasadInstability.GenericWeights

/-! # The contracting family on rational points -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted
open GroupScheme.GmCoordinateAction
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u i j

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private theorem cocharacter_extend {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    (φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M) (t : Fˣ) :
    Lie.affineBaseChangeEquiv F K M K
      (unitPoint (C := CommAlgCat.of (CommRingCat.of K) K) (Units.map (algebraMap F K) t) ≫
        (Dynamic.baseChangeCocharacter (Spec.algebraMap F K) φ).hom.hom) =
      GaloisPoint.extend F K M
        (unitPoint (C := CommAlgCat.of (CommRingCat.of F) F) t ≫ φ.hom.hom) := by
  let u := unitPoint (C := CommAlgCat.of (CommRingCat.of K) K) (Units.map (algebraMap F K) t)
  rw [IntegralModel.affineBaseChangeEquiv_cocharacter]
  have h := IntegralModel.characterValue_powerHom_pullback (R := F) (K := K) (A := K) 1 u
  simp only [Lie.characterValue, Gm.powerHom_apply, Gm.comp_zsmul_id, zpow_one] at h
  have he : Lie.affineBaseChangeEquiv F K (Gm (Spec (CommRingCat.of F))).toGrp K
      (u ≫ (Gm.baseChangeIso (Spec.algebraMap F K)).inv.hom.hom) =
      unitPoint (C := CommAlgCat.of (CommRingCat.of F) K) (Units.map (algebraMap F K) t) := by
    apply (Gm.affinePointsEquiv
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))).hom).injective
    refine h.trans ?_
    refine Eq.trans (b := Units.map (algebraMap F K) t) ?_ ?_
    · exact MulEquiv.apply_symm_apply _ _
    · exact (MulEquiv.apply_symm_apply _ _).symm
  rw [he]
  have hm := unitPoint_map (R := CommRingCat.of F) (C := CommAlgCat.of (CommRingCat.of F) F)
    (D := CommAlgCat.of (CommRingCat.of F) K) (CommAlgCat.ofHom (Algebra.ofId F K)) t
  refine (congrArg (fun z => z ≫ φ.hom.hom) hm).trans ?_
  rw [Category.assoc]
  rfl

private def linearLift {F K : Type u} [Field F] [Field K] [Algebra F K]
    {V W Z : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (f : V →ₛₗ[(Algebra.ofId F K).toRingHom] W)
    (e : Z ≃ₗ[K] W) :
    letI : Module F Z := Module.compHom _ (algebraMap F K)
    V →ₗ[F] Z :=
  letI : Module F Z := Module.compHom _ (algebraMap F K)
  { toFun := fun v => e.symm (f v)
    map_add' := fun a b => by rw [map_add, map_add]
    map_smul' := fun c a => by
      change e.symm (f (c • a)) = algebraMap F K c • e.symm (f a)
      rw [map_smulₛₗ, map_smul]
      rfl }

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance


theorem rationalKostantRay : RationalKostantRayStatement.{u,i,j} := by
  intro F K _ _ _ _ _ _ M _ _ P _ hp hc V J
  let MK := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
  let e := Lie.kernelBaseChangeLinearEquiv F K M K
  let p := P.toSplitPinning
  have hf : e (principalMinus p) ∈ GeometricLie.Fixed K M := by
    intro σ
    exact e.symm_apply_eq.mp (KostantGalois.minus_fixed σ P (hp σ) hc)
  obtain ⟨x, hx⟩ := (GeometricLie.fixedEquiv K M).surjective ⟨_, hf⟩
  have hx' : J x = principalMinus p := e.symm_apply_eq.mpr (congrArg Subtype.val hx)
  have hj : Function.Injective J := fun _ _ h =>
    Lie.lieKernelMapLinear_base_injective F K M (e.symm.injective h)
  let φ := PinnedRadicalProof.descendedGm P hp
  let α (t : Fˣ) : rationalPoints M := (AffineWeil.sectionsCoeffEquiv F M).symm
    (unitPoint (C := CommAlgCat.of (CommRingCat.of F) F) t ≫ φ.hom.hom)
  refine ⟨x, α, hx', fun z hz => hj (hz.trans hx'.symm), ?_⟩
  intro _ _ _ s hs y hy
  let : Module F (Additive (lieKernel MK K)) := Module.compHom _ (algebraMap F K)
  let j₀ := linearLift (F := F) (K := K) (lieKernelMapLinear M (Algebra.ofId F K)) e
  refine kostantContraction F K MK p hc j₀ α s hj ?_ hs x y hx' hy
  intro t z
  have hφ : Dynamic.baseChangeCocharacter (Spec.algebraMap F K) φ = principalGm p :=
    InfiniteGaloisCocharacterDescent.baseChange_descend F K M _
      (PinnedRadicalProof.isInvariant_principalGm P hp)
  change e.symm (GeometricLie.extend K M (α t • z)).val = adjoint MK K _
    (e.symm (GeometricLie.extend K M z).val)
  apply e.symm_apply_eq.mpr
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, ← hφ, cocharacter_extend,
    LinearEquiv.apply_symm_apply, GeometricLie.extend_smul]
  unfold α
  rw [MulEquiv.apply_symm_apply]
  rfl

end Langlands.Endoscopy.Tempered
