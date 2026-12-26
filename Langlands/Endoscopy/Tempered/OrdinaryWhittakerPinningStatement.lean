import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.Tempered.WhittakerLoweringStatement
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Adapting the quasi-split pinning of an ordinary context to the Whittaker vector -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted LieTrace
open GroupScheme.Lie GroupScheme.LocalSplitCell TransferFactor Data Parameter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

private local instance affineGa {K : Type u} [Field K] : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

set_option maxHeartbeats 1500000 in
/-- The rational vector with unit simple character can serve as the principal
lowering vector without changing the ordinary rows or the matching diagrams. -/
def OrdinaryWhittakerPinningStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K M M H) [IsAffineHom C.pinS.torus.toGrp.X.hom],
    let p := C.pinS.toSplitPinning
    let V := Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
    let X := p.pinning.rootVector
    let e := kernelBaseChangeLinearEquiv F K M K
    ∀ (β : LinearMap.BilinForm K V), (∀ h x y, β ⁅h, x⁆ y = β h ⁅x, y⁆) →
    ∀ (x : RationalLie.Space M),
      let Y := e.symm (GeometricLie.extend K M x).val
      Y ∈ (⨆ a : p.base.support, weightSpace p.inclusion (-p.rootDatum.root a)) →
      (∀ a, β (X a) Y = 1) →
      ∃ (y : p.base.support → V) (c : p.base.support → ℤ)
        (t : RootPinning p.inclusion p.rootDatum p.base),
        let b := fun a => β (X a) (y a)
        let Q : GaloisPinningData F K M := {C.pinS with pinning := t}
        (∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a)) ∧
        (∀ a : p.base.support, ⁅X a, y a⁆ = cocharacterLieVector
          (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) ∧
        (∀ a, b a ≠ 0) ∧ Y = ∑ a, (b a)⁻¹ • y a ∧
        (∀ (σ : K ≃ₐ[F] K) (a d : p.base.support),
          (C.pinS.galoisAction σ).indexEquiv a = d → σ (b a) = b d) ∧
        (∀ a, 0 < c a) ∧ IsPrincipalExpansion p c ∧
        (∀ a, t.rootVector a = ((c a : K) * b a) • X a) ∧
        Y = principalMinus Q.toSplitPinning ∧ Nonempty (KostantRootMaps Q.toSplitPinning c) ∧
        (∀ (m : KostantRootMaps Q.toSplitPinning c) (a : p.base.support),
          targetMapLinear (m.pos a) K (gaEpsilon K) = b a • X a ∧
          targetMapLinear (m.neg a) K (gaEpsilon K) = (b a)⁻¹ • y a) ∧
        ∃ (hQ : IsRationalSplitting Q)
          (hd : ∃ j : PinnedDualTorus Q →* ComplexGL C.L.n, ∃ r s,
            IsLGroupSplitting C.L.group Q (MonoidHom.id _) j r s ∧
            IsCompatibleDualTori Q C.pinH j C.jH C.ell.toAddMonoidHom),
          let C' : OrdinaryContext K M M H :=
            {C with pinS := Q, split := ⟨hQ, C.split.2⟩, dualS := hd}
          C'.Rows = C.Rows ∧ ∀ z v, ∃ f : C.Diagram z v ≃ C'.Diagram z v,
            ∀ d, (f d).X = d.X ∧ (f d).z = d.z ∧ (f d).lift = d.lift

end Langlands.Endoscopy.Tempered
