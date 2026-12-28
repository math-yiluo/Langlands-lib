import Langlands.Endoscopy.Transfer.ExponentialTransfer
import Langlands.Endoscopy.LieTrace.OrdinaryImplication
import Langlands.Endoscopy.Tempered.StableDiscriminantStatement

/-! # The ordinary exponential comparison and transfer on semisimple charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u v z w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {A : LocalMatching X Y} {ψ : UnitaryAdditiveCharacter F}
  {D : LieKernel.OrdinaryData X.G Y.H} {P : LieKernel.Kernel X.G ψ}
  {Q : LieKernel.Kernel Y.H ψ} {L : Chart X.α} {M : Chart Y.θ} {B : Lift Y.S M}

namespace Neighborhood
variable (C : Neighborhood A D P Q L M B)

/-- The group factor before multiplication by the twist and discriminant factors. -/
def groupTerm (p : C.Index) (i : Fin (C.data p).R.n) : ℂ :=
  A.N.extend Y.E A.A.Δ p.val.val ((C.data p).src i).val.val

/-- The coefficient of the normalized Lie orbital integral. -/
def lieTerm (p : C.Index) (i : Fin (C.data p).R.n) : ℂ :=
  D.Δ (C.data p).y.val ((C.data p).R.point i)

/-- Relative comparison on the coefficients of normalized orbital integrals. -/
def NormalizedRelative : Prop :=
  ∀ (p q : C.Index) (i : Fin (C.data p).R.n) (j : Fin (C.data q).R.n),
    C.groupTerm p i * C.lieTerm q j = C.groupTerm q j * C.lieTerm p i

end Neighborhood

/-- The Lie comparison and geometric exponential data for one centralizer. -/
structure OrdinaryChart [CharZero F] (A : LocalMatching X Y) where
  S : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.X.hom]
  [finite : LocallyOfFiniteType S.X.hom]
  ψ : UnitaryAdditiveCharacter F
  context : LieTrace.OrdinaryContext (AlgebraicClosure F) X.G S Y.H
  D : LieKernel.OrdinaryData X.G Y.H
  P : LieKernel.Kernel X.G ψ
  R : LieKernel.Kernel S ψ
  Q : LieKernel.Kernel Y.H ψ
  geometry : LieTrace.OrdinaryGeometry context D
  measures : context.Compatible P R Q
  comparison : LieKernel.OrdinaryComparison (AlgebraicClosure F) D P Q
  source : Chart X.α
  target : Chart Y.θ
  lift : Lift Y.S target
  C : Neighborhood A D P Q source target lift
  relative : C.NormalizedRelative

end

/-- The fourth terms agree along exponential charts. The scalar twist
factor then cancels in the relative comparison across arbitrary rows. -/
def ExponentialComparisonStatement : Prop :=
  Tempered.StableDiscriminantStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
      ∀ (α : G ≅ G), α = Iso.refl G →
      ∀ (x : Space G) (g : rationalPoints G), IsLieExponential G x g →
        sqrtDiscriminant α g = (lieDiscriminantFactor F x : ℂ)) ∧
    ∀ {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y),
    (∀ {ψ : UnitaryAdditiveCharacter F} (D : LieKernel.OrdinaryData X.G Y.H)
      (P : LieKernel.Kernel X.G ψ) (Q : LieKernel.Kernel Y.H ψ)
      (L : Chart X.α) (M : Chart Y.θ) (B : Lift Y.S M) (C : Neighborhood A D P Q L M B),
      (∀ (p : C.Index) (i : Fin (C.data p).R.n),
        deltaIV X.α Y.E p.val.val ((C.data p).src i).val =
          (lieDiscriminantFactor F ((C.data p).R.point i) : ℂ) /
            (lieDiscriminantFactor F (C.data p).y.val : ℂ)) ∧
      (C.Relative ↔ C.NormalizedRelative)) ∧
    (LieTrace.OrdinaryImplicationStatement.{u} →
      (Nonempty (OrdinaryChart A) → Descent.AtIdentity A) ∧
      ∀ {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
        (C : Descent.Parameters A S T), ZeroDimensionalSpace T →
        (∀ t, (∀ᶠ p in C.near t, A.N.locus Y.E p.val = ∅) ∨
          ∃ D : Descent.Chart.{u,v,z,w} C t, D.Relative ∧
            (∀ f, ∃ h, D.Restricts f h) ∧ D.Lifts ∧ ∀ i, Nonempty (OrdinaryChart (D.lower i))) →
        ∀ f : X.tests.Test, ∃ g : Y.tests.Test, Matches A.A f g)

end Langlands.Endoscopy.Transfer.Exponential
