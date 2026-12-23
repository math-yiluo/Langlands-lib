import Langlands.Endoscopy.Classification.LocalPrincipalFactorLine
import Langlands.Endoscopy.Classification.LocalPrincipalRows

/-! # Restriction of normalized matching rows to weight-zero roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor
open scoped PointInstances
universe u g r m n

/-- Retain the actual terms indexed by zero-weight orbits. -/
def RootLine.zeroProduct {F : Type u} [Field F] (L : RootLine F) (R : RootProduct F)
    (e : L.D.Orbit ≃ R.Orbit) : RootProduct F where
  Orbit := {O : L.D.Orbit // L.weight (L.D.rep O) = 0}
  term O := R.term (e O.val)

/-- The ambient factors of the matching datum suffice for adaptation when
the matching roots are displayed along split cocharacters. -/
def AdaptedNormStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ (L : RootLine F) (b : Fˣ) (R : RootProduct F) (e : L.D.Orbit ≃ R.Orbit),
      (∀ O, L.AtRoot (L.D.rep O) b (R.term (e O))) →
      Bifactor.RootRestriction (L.zeroProduct R e) R ∧ (L.zeroProduct R e).deltaII = R.deltaII) ∧
    ∀ {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {J : LocalGroup.{m}} {K : LocalGroup.{n}} {τ : MulAut J.X}
    (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
    (R : Row U V θ) (δ : N.rows E) (D : Descent U θ J τ) (D' : Descent V 1 K 1),
    (∀ x : R.source, (R.factor x.val : ℂ) =
      N.twistRoot * N.extend E M.factors.Δ δ.val (C.e.symm x.val.point)) →
    (∀ x : R.source, ∀ h : C.e.symm x.val.point ∈ N.locus E δ.val,
      ∃ (L : RootLine F) (b : Fˣ), L.Displays b (M.factors.relative.roots ⟨(δ.val, _), h⟩)) →
    Function.Injective (fun x : R.source => x.val.point) →
    Function.Injective (fun y : R.target => y.val.point) →
    (∀ x ∈ R.source, D.Adapted x) → (∀ y ∈ R.target, D'.Adapted y) → R.Adapted F D D'

end Langlands.Endoscopy.Classification.PrincipalCuts
