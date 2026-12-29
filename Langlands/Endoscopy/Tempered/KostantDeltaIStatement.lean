import Langlands.Endoscopy.Tempered.KostantSplittingInvariantStatement

/-! # The first transfer factor at a Kostant lift on the simply connected cover -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000 in
/-- For the root differentials at the projected Cartan point, every value
of the first transfer factor is one. -/
def KostantDeltaIStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
      [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover),
    let q := d.toSplitPinning
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ j, t.rootVector j = (c j : K) • q.pinning.rootVector j) →
      let p : SplitPinning _ := {q with pinning := t}
      GoodCharacteristic K p.base → IsPrincipalExpansion p c →
      ∀ (z : RegularCartan p)
        (W : KostantChart (K ≃ₐ[F] K) (GeometricLie.Points K a.cover)
          (Additive (lieKernel a.cover K)) z),
        W.group = (Lie.affineBaseChangeEquiv F K a.cover K).symm →
        ∀ (Y : GeometricLie.Fixed K a.cover) (h : GeometricLie.Points K a.cover),
          IsKostantValue p z.vector (W.lie Y.val) →
          adjoint _ K (W.group h) z.vector = W.lie Y.val →
          ∀ e : q.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus,
            IsConjugatingIso d a.scInclusion h e →
            ∀ (A : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
              (v : ℂˣ), IsDeltaIValue F K a d A sT v →
              let π := (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus
              (∀ α ∈ rootFinset K a.inclusion, (A α : K) =
                (Lie.characterValue (e.hom ≫ π ≫ α) z.ξ.val : DualNumber K).snd) → v = 1

end Langlands.Endoscopy.Tempered
