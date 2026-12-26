import Langlands.Stabilization.Spectral.Examples.GLSharp
import Langlands.Stabilization.Spectral.Theorem.Finer

/-! # Central characters in the finer decomposition for twisted GL(n) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Geometric GroupScheme
  TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Theorem

universe v w v' w' u t z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
  {V : Finset (FinitePlace F)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}

/-- The normalized irreducible discrete term, its central character and
the local matrix charts for the twisted action on representatives. -/
structure GLPair (W : PairTransfer R E ν c) (d : I → ℂ) where
  n : ℕ
  positive : 0 < n
  chart : ∀ u, GLChart (D.localTwist u) n
  trivial : D.omega = 1
  index : I
  discrete : S.part d V ν c = Pi.single index 1
  central : ∀ u, (AtPlace F u)ˣ →* ℂˣ
  quadratic : ∀ u z, central u z ^ 2 = 1
  scalar : ∀ u z b, (chart u).IsScalar z b → ∀ v,
    (S.rep index).rho (ofPlace F G u (AdelicTwist.localPoints G u b)) v =
      (central u z : ℂ) • v
  extension : ∃ χ : A.C (places V),
    ∀ u, (chart u).Corresponds (A.component χ u) (central u)
  pullback : ∀ (x : Displayed D (places V)) (s : ∀ u : ↥(places V), (AtPlace F u)ˣ),
    (∀ u : ↥(places V), (chart u).Root (s u) (x u)) →
    ∀ f : D.Test, IsUnitOff K.L V f.val → ∀ y q : AdelicGroupPoints F G,
    (∀ u : ↥(places V), Conjugates (D.localTwist u) (x u)
      ((AdelicTwist.localPoints G u).symm (atPlace F G u y))
      ((AdelicTwist.localPoints G u).symm (atPlace F G u q))) →
    (∀ u ∉ places V, atPlace F G u y = atPlace F G u q) → (W.move x f).val y = f.val q

namespace GLPair

variable {W : PairTransfer R E ν c} {d : I → ℂ} (X : GLPair W d)

/-- The local square-root tests at every place, including those outside `V`. -/
def Matches (χ : A.H →* ℂˣ) : Prop :=
  ∀ u, (X.chart u).Corresponds (χ.comp (A.single u)) (X.central u)

def selectedData : Finset E.J := (E.E V).filter fun j => X.Matches (W.data j).character.val

end GLPair

/-- MW X.8.3, the proposition and the trace of (1). -/
def GLProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
    {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {V : Finset (FinitePlace F)}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    {W : PairTransfer R E ν c} {d : I → ℂ} (X : GLPair W d)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D),
    P.Realizes K S N d → E.Inputs N → E.TraceIdentity P → ram ⊆ V → A.Large (places V) →
    (∃! χ : A.C (places V), X.Matches χ.val) ∧
    ∀ f : D.Test, IsUnitOff K.L V f.val →
      P.value K V ν c f 0 = (S.rep X.index).character f ∧
      (∀ ξ : A.C (places V), ∀ s, W.printed P ξ f s =
        if X.Matches ξ.val then P.value K V ν c f 0 else 0) ∧
      ∀ g, E.MatchesTest V f g → (S.rep X.index).character f =
        ∑ j ∈ X.selectedData, E.weight j * stableValue E ν c g j

end Langlands.Stabilization.Spectral.Examples

#check Langlands.Stabilization.Spectral.Examples.GLPair
#check Langlands.Stabilization.Spectral.Examples.GLProjectionStatement
