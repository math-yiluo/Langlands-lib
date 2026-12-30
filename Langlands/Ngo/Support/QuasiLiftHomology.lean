import Langlands.Ngo.Support.GroupTraceAction
import Langlands.Ngo.Support.FiberPushDuality

/-! # Multiplication by an integer on first compact homology -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- If a quasi-lift followed by projection is multiplication by `N`, the
normalized pushes compose to the scalar `N` in homological degree one. -/
def QuasiLiftHomologyStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (P : Over (Spec (.of K))) [LocallyOfFiniteType P.hom] [QuasiCompact P.hom]
      [IsSeparated P.hom] (e : ℕ) [SmoothOfRelativeDimension e P.hom]
      (a : G.X ⟶ P) (q : P ⟶ G.X) (N : ℕ), a ≫ q = (𝟙 G.X) ^ N →
    ∀ (u : fiberHomologyComplex ℓ G.X d ⟶ fiberHomologyComplex ℓ P e)
      (v : fiberHomologyComplex ℓ P e ⟶ fiberHomologyComplex ℓ G.X d),
      IsHomologyPush ℓ (comp_toPoint a) d e u → IsHomologyPush ℓ (comp_toPoint q) e d v →
      ∀ x : fiberHomology ℓ G.X d 1, (gradedHom ℓ K 1).map v.hom
        ((gradedHom ℓ K 1).map u.hom x) = (N : PadicAlgCl ℓ) • x

end Langlands.Ngo.Support
