import Langlands.Endoscopy.Classification.LocalPrincipalAdaptedNorm
import Langlands.Endoscopy.Classification.LocalPrincipalRootRegular

/-! # Central deformation of rational matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances _root_.Topology
universe u g r m n

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}

/-- Movement of the measured rational classes, without conditions on the
transfer factors. The polynomial may depend on the original row. -/
def MeasuredMotion (D : Descent U θ I τ) (D' : Descent V 1 J 1)
    (rows : Set (Row U V θ)) (X : Set I.X) (Y : Set J.X)
    (z : Fˣ →ₜ* Subgroup.center I.X) (w : Fˣ →ₜ* Subgroup.center J.X) (t : Fˣ) : Prop :=
  ∀ R ∈ rows, (∀ x ∈ R.source, x.point ∈ D.chart.i '' X) →
    (∀ y ∈ R.target, y.point ∈ D'.chart.i '' Y) →
    (∀ x ∈ R.source, D.Adapted x) ∧ (∀ y ∈ R.target, D'.Adapted y) ∧
    ∃ p : Polynomial F, p ≠ 0 ∧ ∀ᶠ a : Fˣ in 𝓝 1, p.eval (a : F) ≠ 0 →
      ∃ T ∈ rows, (∀ x ∈ T.source, D.Adapted x) ∧ (∀ y ∈ T.target, D'.Adapted y) ∧
        ∃ (e : R.source ≃ T.source) (f : R.target ≃ T.target),
          (∀ x, D.Along (z (a / t)) x.val (e x).val) ∧
          (∀ y, D'.Along (w (a / t)) y.val (f y).val)

/-- Common root and pairing data on rational matches. The original and
translated target points may be any representatives in the indicated
geometric classes. The cycle is ordered with the new match first. -/
def CentralParameter.OnChambers [CharZero F] (A : CentralParameter F)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
    (B : OrbitChart (Rational.group S.dg) V 1 1)
    (D : Descent U θ I τ) (D' : Descent V 1 J 1) (X : Set I.X) (Y : Set J.X)
    (z : Fˣ →ₜ* Subgroup.center I.X) (w : Fˣ →ₜ* Subgroup.center J.X) : Prop :=
  ∀ (δ : N.rows E) (x : U.X) (y : V.X), x ∈ D.chart.i '' X → y ∈ D'.chart.i '' Y →
    ∀ h : C.e.symm x ∈ N.locus E δ.val, geometricConjugate (Iso.refl H) δ.val.val (B.e.symm y) →
    let p : N.Pairs E := ⟨(δ.val, _), h⟩
    ∃ L : RootLine F, L.Displays 1 (M.factors.relative.roots p) ∧
      ∀ b : Fˣ, L.RegularScalar b → ∀ (ε : N.rows E) (x' : U.X) (y' : V.X),
        x' = D.chart.i (z b).val * x → y' = D'.chart.i (w b).val * y →
        ∀ k : C.e.symm x' ∈ N.locus E ε.val,
        geometricConjugate (Iso.refl H) ε.val.val (B.e.symm y') →
        let q : N.Pairs E := ⟨(ε.val, _), k⟩
        L.Displays b (M.factors.relative.roots q) ∧
          A.Restricts b (M.factors.relative.cycles q p)

/-- The character determined by the split pairing gives central deformation
of every saturated rational row in the chambers. -/
def NormFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : CentralParameter F)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
    (B : OrbitChart (Rational.group S.dg) V 1 1)
    (D : Descent U θ I τ) (D' : Descent V 1 J 1) (X : Set I.X) (Y : Set J.X)
    (z : Fˣ →ₜ* Subgroup.center I.X) (w : Fˣ →ₜ* Subgroup.center J.X) (t : Fˣ),
    let rows := saturation (Row.push C B '' M.fixed)
    MeasuredMotion D D' rows X Y z w t → A.OnChambers M C B D D' X Y z w →
      Deforms F D D' rows X Y (z t) (w t) (A.value t)

end Langlands.Endoscopy.Classification.PrincipalCuts
