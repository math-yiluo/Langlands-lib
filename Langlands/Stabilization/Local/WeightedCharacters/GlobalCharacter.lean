import Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphic
import Langlands.Stabilization.Local.WeightedCharacters.UnramifiedGrowth
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
import Langlands.TraceFormula.TwistedDiscrete.WeightedGrowth

/-! # The ordinary global weighted character on the imaginary quotients -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory

universe u v w e x t r k b

/-- An unramified family outside the finite places of `V`, with its
quasi-automorphy in the given system of twisted adelic groups. -/
structure GlobalParameter where
  F : Type
  [field : Field F]
  [number : NumberField F]
  V : Finset (Langlands.Global.FinitePlace F)
  W : Type w
  [group : Group W]
  [top : TopologicalSpace W]
  Fr : Outside V → W
  J : Type r
  S : SphericalSystem.{w,e,x,t,r} Fr J
  i : J
  c : FrobeniusFamily Fr (S.model i).R
  quasi : QuasiAutomorphic S i c

attribute [instance] GlobalParameter.field GlobalParameter.number GlobalParameter.group
  GlobalParameter.top

namespace GlobalParameter

variable (C : GlobalParameter.{w,e,x,t,r})

def N (v : Outside C.V) := Ideal.absNorm v.val.asIdeal

/-- The positive Euler polynomials use the chosen representative of `c`.
`OppositeWeights` already carries the conjugate polynomials for the negative roots. -/
def FromParameter (D : OppositeWeights (Outside C.V) C.N) : Prop :=
  ∃ (A : AdjointTest (C.S.model C.i).R)
    (h : ∀ v, ∀ X ∈ A.space, matrixAd (C.c.matrix v) X ∈ A.space),
    D.p = adjointEuler A.space C.c.matrix h

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type b} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {axis : E →ₗ[ℝ] V} {A : Submodule ℝ E}

def Adjoint : WeightBlock C.N axis A → Prop
  | .base _ | .absent _ => True
  | .line D _ _ _ _ _ => ∀ j, C.FromParameter (D j)

end GlobalParameter

attribute [local instance] SphericalModel.normA SphericalModel.innerA SphericalModel.finiteA

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type x}

/-- The X.4.1 weight data for the given family, with the imaginary axis
in coordinates on the split component of the inducing group. -/
structure GlobalWeights (C : GlobalParameter.{w,e,x,t,r}) (S : UnramifiedSystem T E Λ) where
  coordinates : (C.S.model C.i).A ≃ₗ[ℝ] E
  full : S.aM = ⊤
  nested : ∀ l (p : ↥(S.pairs l)), S.a l ≤ S.a p.val.1 ∧ S.a l ≤ S.a p.val.2
  V : Type b
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  axis : E →ₗ[ℝ] V
  I : Type k
  blocks : I → ∀ l, WeightBlock C.N axis (S.a l)
  adjoint : ∀ i l, C.Adjoint (blocks i l)
  tree : WeightTree I

attribute [instance] GlobalWeights.norm GlobalWeights.space

/-- The invariant row at residual parameter and height zero. `J` uses
the representation induced with the given relative imaginary twist. -/
structure InducedRow (A : Tests.{u,v}) where
  Γ : Type x
  [order : PartialOrder Γ]
  [finite : Fintype Γ]
  B : Γ → Tests.{u,v}
  g : Γ
  input : A.Q ≃ₗ[ℂ] (B g).Q
  maps : CompactSystem B
  J : ∀ m, (B m).Test →ₗ[ℂ] ℂ

attribute [instance] InducedRow.order InducedRow.finite

def InducedRow.invariant {A : Tests.{u,v}} (R : InducedRow.{u,v,x} A) : A.Q →ₗ[ℂ] ℂ :=
  (R.maps.compactTheta R.J R.g).comp R.input.toLinearMap

namespace GlobalWeights

variable {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ}
    (B : GlobalWeights.{w,e,x,t,r,k,b} C S)

abbrev Relative (S : UnramifiedSystem T E Λ) (l : Λ) := ↥(S.a l)ᗮ

def weight (l : Λ) (z : Relative S l) := S.character B.blocks B.tree l (B.axis z.val)

variable [MeasurableSpace E] [BorelSpace E] [Fintype Λ]
    (μ : ∀ l, Measure (Relative S l)) {A : Tests.{u,v}}
    (R : ∀ l, Relative S l → InducedRow.{u,v,x} A)

def ordinary (f : A.Q) := value μ B.weight (fun l z => (R l z).invariant f)

end GlobalWeights

open GlobalWeights

/-- X.4.9 (1), pp. 1200–1201. Passage from full to relative spectral
parameters, absolute convergence and linearity. -/
def GlobalCharacterStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Λ : Type x} [Fintype Λ]
    {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ}
    (B : GlobalWeights.{w,e,x,t,r,k,b} C S) (μ : ∀ l, Measure (Relative S l))
    [∀ l, (μ l).IsAddHaarMeasure], (∀ i l, (B.blocks i l).ScalarBounds) →
    (∀ l, (∀ z, S.character B.blocks B.tree l (B.axis z) =
      B.weight l ((S.a l)ᗮ.orthogonalProjectionOnto z)) ∧
      ∃ n, WeightedL1 (μ l) (B.weight l) n) ∧
    ∀ {A : Tests.{u,v}} (R : ∀ l, Relative S l → InducedRow.{u,v,x} A),
      (∀ f l, RapidDecay (μ l) (fun z => (R l z).invariant f)) →
      (∀ f, Converges μ B.weight (fun l z => (R l z).invariant f)) ∧
      IsLinearMap ℂ (B.ordinary μ R)

end Langlands.Stabilization.Local.WeightedCharacters
