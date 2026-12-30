import Langlands.Endoscopy.Tempered.KostantCoverIncidentStatement
import Langlands.Endoscopy.Tempered.SplitRegularStatement
import Langlands.Endoscopy.Tempered.UnitaryRegularStatement
import Langlands.Endoscopy.Generic.EvenShift

/-! # The projected opposite sum in the classical coefficient coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open EvenOrthogonal Generic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000 in
/-- In compatible pinned matrix coordinates, the classical Whittaker coefficient
representatives are conjugate to the projected lowering vector. -/
def ClassicalOppositeStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType G.X.hom]
    (π : M ⟶ G) (d : GaloisPinningData F K M), IsRationalSplitting d →
    let p := d.toSplitPinning
    let V := Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
    let J := fun z : RationalLie.Space M => Additive.ofMul (Lie.kernelFieldExtension (K := K) M z.toMul)
    let f := Lie.targetMapLinear π F
    ∃ (c : p.base.support → ℤ) (t : RootPinning p.inclusion p.rootDatum p.base),
      let Q : GaloisPinningData F K M := {d with pinning := t}
      IsPrincipalExpansion p c ∧ (∀ j, t.rootVector j = (c j : K) • p.pinning.rootVector j) ∧
      IsRationalSplitting Q ∧ (∃ Y₀, J Y₀ = principalMinus Q.toSplitPinning) ∧
      ∀ Y₀, J Y₀ = principalMinus Q.toSplitPinning →
      ∀ y : p.base.support → V,
        (∀ j : p.base.support, y j ∈ weightSpace p.inclusion (-p.rootDatum.root j)) →
        (∀ j : p.base.support, ⁅p.pinning.rootVector j, y j⁆ = Lie.cocharacterLieVector
          (CommGroupScheme.groupHom (p.rootDatum.coroot j) ≫ p.inclusion)) →
      ∀ N : RationalLie.Space G,
        let orbit := ∃ g : rationalPoints G, g • f Y₀ = N
        (∀ (b : SplitBC.Family) (n : ℕ) (e : p.base.support ≃ Fin n)
          (A : RationalLie.Space G → SplitBC.Mat b n F), Function.Injective A →
          (∀ g : SplitBC.points b n F, g ∈ SplitBC.torus b n F → ∃ h : rationalPoints G,
            ∀ z, A (h • z) = g.val.val * A z * (g.val⁻¹).val) →
          ∀ L : V →ₗ[K] SplitBC.Mat b n K, (∀ z, L (J z) = (A (f z)).map (algebraMap F K)) →
          (∀ j, L (y j) = (SplitBC.negativeSimple b F (e j)).map (algebraMap F K)) →
          ((∃ g : SplitBC.points b n F, g ∈ SplitBC.torus b n F ∧
            A N = g.val.val * (∑ i : Fin n, SplitBC.negativeSimple b F i) * (g.val⁻¹).val) ∨
           A N = ∑ i : Fin n, (SplitBC.simpleTrace b F i)⁻¹ • SplitBC.negativeSimple b F i) →
          orbit) ∧
        (∀ (m : ℕ) (a : Fˣ) (r : K), r ^ 2 = algebraMap F K a.val →
          ∀ (e : p.base.support ≃ Simple m) (A : RationalLie.Space G → Matrix (Index m) (Index m) F),
          Function.Injective A → (∀ g : evenPoints m a, ∃ h : rationalPoints G,
            ∀ z, A (h • z) = g.val.val * A z * (g.val⁻¹).val) →
          ∀ L : V →ₗ[K] Matrix (Index m) (Index m) K,
          (∀ z, L (J z) * changeBasis m r = changeBasis m r * (A (f z)).map (algebraMap F K)) →
          (∀ j, L (y j) = negativeSimple K (e j)) →
          A N = (2 : F)⁻¹ • EvenShift.shift m F → orbit) ∧
        (∀ (E : Type) [Field E] (ιK : E →+* K) (n : ℕ) (e : p.base.support ≃ Fin n)
          (A : RationalLie.Space G → Matrix (Fin (n+1)) (Fin (n+1)) E), Function.Injective A →
          ∀ L : V →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K,
          (∀ z, L (J z) = (A (f z)).map ιK) →
          (∀ j, L (y j) = Matrix.single (e j).succ (e j).castSucc 1) →
          A N = UnitaryRegular.opposite n E → f Y₀ = N ∧ orbit)

end Langlands.Endoscopy.Tempered
