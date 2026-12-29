import Langlands.Endoscopy.Tempered.KostantSplittingInvariantStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # The splitting factor in an ordinary Lie diagram with a central shift -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000 in
/-- A central tangent added to the projected Cartan point leaves the
first factor of the ordinary Lie diagram equal to one. -/
def KostantFactorChoiceStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y : RationalLie.Space H} {x : RationalLie.Space G}
    {D : C.Diagram y x} (b : FactorChoice D), IsConnectedReductive S →
    let a := D.choice
    let d := C.pinSC
    let q := d.toSplitPinning
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ j, t.rootVector j = (c j : K) • q.pinning.rootVector j) →
      let p : SplitPinning _ := {q with pinning := t}
      GoodCharacteristic K p.base → IsPrincipalExpansion p c →
      ∀ (z : RegularCartan p)
        (W : KostantChart (K ≃ₐ[F] K) (GeometricLie.Points K C.sc.cover)
          (Additive (lieKernel C.sc.cover K)) z),
        W.group = (Lie.affineBaseChangeEquiv F K C.sc.cover K).symm →
        ∀ (Y : GeometricLie.Fixed K C.sc.cover) (h : GeometricLie.Points K C.sc.cover),
          IsKostantValue p z.vector (W.lie Y.val) →
          adjoint _ K (W.group h) z.vector = W.lie Y.val →
          let A := CommGroupScheme.baseChange (algebraBaseMap F K)
          ∀ e : q.torus ≅ A.obj a.scTorus, IsConjugatingIso d a.scInclusion h e →
          ∀ (Z : GroupScheme (Spec (CommRingCat.of K))) (w : Z ⟶ (A.obj a.torus).toGrp),
            IsCentral (w ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) →
            ∀ s : lieKernel Z K,
              let u := (Lie.kernelBaseChangeEquiv F K a.torus.toGrp K).symm
                (lieKernelMap a.torus.toGrp (Algebra.ofId F K) D.target.Z.t)
              u.val = ((z.ξ.val ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫
                (CommGroupScheme.groupHom (A.map a.scToTorus)).hom.hom) *
                  (s.val ≫ w.hom.hom) → b.I = 1

end Langlands.Endoscopy.Tempered
