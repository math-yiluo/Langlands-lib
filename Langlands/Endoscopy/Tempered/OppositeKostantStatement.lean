import Langlands.Endoscopy.Tempered.KostantCoverFactorStatement
import Langlands.Endoscopy.Tempered.WhittakerLoweringStatement

/-! # The opposite splitting and the rational Kostant section -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000 in
/-- The unweighted opposite sum descends and is the distinguished point of a
rational Kostant slice. The simple character gives the other sum in the same
opposite root vectors. -/
def OppositeKostantStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (d : GaloisPinningData F K M), IsRationalSplitting d →
    let p := d.toSplitPinning
    let V := Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
    let X := p.pinning.rootVector
    let opp := fun y : p.base.support → V =>
      (∀ j : p.base.support, y j ∈ weightSpace p.inclusion (-p.rootDatum.root j)) ∧
      (∀ j : p.base.support, ⁅X j, y j⁆ = Lie.cocharacterLieVector
        (CommGroupScheme.groupHom (p.rootDatum.coroot j) ≫ p.inclusion))
    ∃ (c : p.base.support → ℤ) (t : RootPinning p.inclusion p.rootDatum p.base)
      (Y₀ : RationalLie.Space M),
      let Q : GaloisPinningData F K M := {d with pinning := t}
      let Z := Additive.ofMul (Lie.kernelFieldExtension (K := K) M Y₀.toMul)
      (∀ j, 0 < c j) ∧ IsPrincipalExpansion p c ∧
      (∀ j, t.rootVector j = (c j : K) • X j) ∧ IsRationalSplitting Q ∧
      Z = principalMinus Q.toSplitPinning ∧ (∃ y, opp y) ∧ (∀ y, opp y → Z = ∑ j, y j) ∧
      ∀ β : LinearMap.BilinForm K V, (∀ h x y, β ⁅h, x⁆ y = β h ⁅x, y⁆) →
        ∀ Y : V, Y ∈ (⨆ j : p.base.support, weightSpace p.inclusion (-p.rootDatum.root j)) →
        (∀ j, β (X j) Y = 1) →
        ∃ y, opp y ∧ (∀ j, β (X j) (y j) ≠ 0) ∧
          Z = ∑ j, y j ∧ Y = ∑ j, (β (X j) (y j))⁻¹ • y j

end Langlands.Endoscopy.Tempered
