import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperProducts
import Langlands.Stabilization.StandardModel.PureComponentForms

/-! # Local proportionality on a generating family of complementary tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5800
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.StandardModel
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v x c g m f h s a w y k r d b e

/-- At the distinguished place, at the auxiliary and infinite places, and
at each extra unramified place, compare the local functionals after the
shift by the distinguished component. Extend by continuity in the supplied
test topology. -/
def LocalBalanceStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {σ : HeckeData.Symmetries F X.G} {p : FinitePlace F}
    {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    {D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E}
    (U : PurePlaces D X.G p) (ht : U.Admissible X.D σ)
    {index : J → ψ.Components} (R : U.LocalForms ψ index) (A : ComponentForms ψ X.D σ p),
    R.Products ht A →
    (∀ x : ψ.Components, ∃ (α : ℂ) (β : (D.S ⊕ D.A) ⊕ D.W → ℂ),
      α * (∏ j ∈ (Finset.univ.disjSum Finset.univ : Finset (D.S ⊕ D.A)), β (.inl j)) = 1 ∧
      (∀ j, β (.inr j) = 1) ∧
      (∀ l : X.D.localTests σ (.inr p),
        (R.main x).op l.val = α * (R.main (ψ.s * x)).endo l.val) ∧
      ∀ z : D.Test, ∀ j ∈ PurePlaces.window z,
        (R.rest x j).op (U.factor z.src j) = β j * (R.rest (ψ.s * x) j).endo (U.factor z.src j)) →
    ∀ [TopologicalSpace ↥(X.D.awayTests σ (.inr p))],
      let pure : D.Test → X.D.awayTests σ (.inr p) := fun z => ⟨_, ht.rest_mem z⟩
      Dense (Submodule.span ℂ (Set.range pure) : Set ↥(X.D.awayTests σ (.inr p))) →
      (∀ x, Continuous (A.opAway x)) → (∀ x, Continuous (A.endoAway x)) →
      OccurrenceModel.BalancedFactors A

end Langlands.Endoscopy.GlobalPacket.Exhaustion
