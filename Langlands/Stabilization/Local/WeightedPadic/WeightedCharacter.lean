import Langlands.Stabilization.Local.WeightedPadic.HeightSupport
import Langlands.Stabilization.Local.WeightedReal.RegularWeight

/-! # Twisted p-adic weighted characters on finite blocks of the induced action -/

noncomputable section
open Classical MeasureTheory Filter
open scoped Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis BaseChange JacquetLanglands GMFamily Spectral
open TraceFormula.Ordinary.WeightedCharacter WeightedReal

universe u v w r s t

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}

/-- A finite block of the compact realization. The two parameters are the imaginary
twist and the auxiliary variable of the chamber family, respectively. -/
structure WeightBlock (Λ : AddSubgroup E) (V : Type w) [AddCommGroup V] [Module ℂ V]
    (a : Submodule ℝ B) where
  H : Type s
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [finiteH : FiniteDimensional ℂ H]
  incl : H →ₗ[ℂ] V
  inj : Function.Injective incl
  K : Finset B → Type s
  [normK : ∀ Q, NormedAddCommGroup (K Q)]
  [spaceK : ∀ Q, NormedSpace ℂ (K Q)]
  J : RealTorus Λ → ∀ Q, StrongDual ℝ a → H →L[ℂ] K Q
  opp : RealTorus Λ → ∀ Q, StrongDual ℝ a → K Q →L[ℂ] H
  numerator : Λ →₀ (H →L[ℂ] H)
  denominator : Λ →₀ ℂ

attribute [instance] WeightBlock.normH WeightBlock.innerH WeightBlock.finiteH
  WeightBlock.normK WeightBlock.spaceK

namespace WeightBlock

variable (P : WeightBlock.{v,w,r,s} Λ V a)

/-- The prescribed rational continuation, after cancelling singular factors. -/
def den (μ : RealTorus Λ) : ℂ :=
  P.denominator.sum fun X c => phase X μ * c

def weight (μ : RealTorus Λ) : P.H →L[ℂ] P.H :=
  (P.den μ)⁻¹ • P.numerator.sum fun X A => phase X μ • A

/-- General position for the intertwiners, with a pole-free fraction for the
resulting block weight on the imaginary torus. -/
def Regular (R : Finset B) (S : Set (RealTorus Λ)) : Prop :=
  (∀ μ, P.den μ ≠ 0) ∧ ∀ μ ∈ S,
    RegularWeight.RegularData R a (P.J μ) (P.opp μ) ∧
    RegularWeight.weight R a (P.J μ) (P.opp μ) = P.weight μ

end WeightBlock

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {I : Type t}

/-- Common space of the admissible induced representations. `origin` is their
twisted action at the chosen point, including the phase of the origin. -/
structure InducedAction (Λ : AddSubgroup E) (G : Type u) [Group G] [TopologicalSpace G]
    (V : Type w) [AddCommGroup V] [Module ℂ V] where
  ρ : RealTorus Λ → Representation ℂ G V
  admissible : ∀ μ, IsAdmissible (ρ μ)
  origin : RealTorus Λ → Module.End ℂ V

namespace InducedAction
variable (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure]

/-- The compactly integrated twisted action in the origin chart. -/
def integrated (μ : RealTorus Λ) (f : SchwartzBruhat G) : finiteRankEnd V :=
  let T := Character.finiteRankIntegratedAction dg (P.ρ μ) (P.admissible μ) f
  ⟨T.val.comp (P.origin μ), T.property.comp_right _⟩

/-- Weighted trace in cyclic order. -/
def weightedCharacter (W : RealTorus Λ → Module.End ℂ V) (μ : RealTorus Λ) : Distribution G :=
  twistedDistribution dg (P.ρ μ) (P.admissible μ) ((P.origin μ).comp (W μ))

/-- At each test the integrated action factors through one block uniformly in the
parameter, and the compression to this block is continuous. -/
def Factors (D : I → WeightBlock.{v,w,r,s} Λ V a) : Prop :=
  ∀ f : SchwartzBruhat G, ∃ (i : I) (U : RealTorus Λ → V →ₗ[ℂ] (D i).H),
    (∀ μ, (P.integrated dg μ f).val = (D i).incl.comp (U μ)) ∧
    Continuous fun μ => ((U μ).comp (D i).incl).toContinuousLinearMap

end InducedAction

variable (D : I → WeightBlock.{v,w,r,s} Λ V a)

/-- Every pair of vectors fits in a common block. Block weights are consistent
on intersections in general position. -/
def CompatibleBlocks (S : Set (RealTorus Λ)) : Prop :=
  (∀ x y : V, ∃ i, x ∈ LinearMap.range (D i).incl ∧ y ∈ LinearMap.range (D i).incl) ∧
  ∀ μ ∈ S, ∀ i j (x : (D i).H) (y : (D j).H), (D i).incl x = (D j).incl y →
    (D i).incl ((D i).weight μ x) = (D j).incl ((D j).weight μ y)

def HasBlockWeights (W : RealTorus Λ → Module.End ℂ V) : Prop :=
  ∀ μ i (x : (D i).H), W μ ((D i).incl x) = (D i).incl ((D i).weight μ x)

/-- Ambient imaginary twists change the induced action by a character.
The intertwining data stay fixed in general position. -/
def AmbientTwists {F : Type*} [AddCommGroup F] [Module ℝ F] {Γ : AddSubgroup F}
    (P : InducedAction Λ G V) (C : HeightChart G Γ)
    (ι : RealTorus Γ →+ RealTorus Λ) (S : Set (RealTorus Λ)) : Prop :=
  ∀ μ ν, P.ρ (μ + ι ν) = Langlands.twist (heightCharacter C.linear ν) (P.ρ μ) ∧
    P.origin (μ + ι ν) = phase C.origin ν • P.origin μ ∧
    (μ ∈ S → μ + ι ν ∈ S ∧ ∀ i,
      (D i).J (μ + ι ν) = (D i).J μ ∧ (D i).opp (μ + ι ν) = (D i).opp μ)

/-- The weight at zero in the auxiliary variable, the global operator on the smooth
space, its finite-rank trace and its imaginary twist laws. -/
def WeightedCharacterStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (R : Finset B) (a : Submodule ℝ B) {I : Type t}
    (D : I → WeightBlock.{v,w,r,s} Λ V a) (P : InducedAction Λ G V)
    (dg : Measure G) [dg.IsHaarMeasure] (S : Set (RealTorus Λ)),
    FullLattice Λ → IsRootSet R → IsLeviSpace R a → Dense S →
    (∀ i, (D i).Regular R S) → CompatibleBlocks D S → P.Factors dg D →
    (∀ i, Continuous (D i).weight) ∧
    (∀ i, ∀ μ ∈ S, Tendsto (BanachWeight.weightedSum R a
        (RegularWeight.chamber a ((D i).J μ) ((D i).opp μ)))
      (𝓝[BanachWeight.regular R a] 0) (𝓝 ((D i).weight μ))) ∧
    (∃! W, HasBlockWeights D W) ∧
    ∀ W, HasBlockWeights D W →
      let J := P.weightedCharacter dg W
      (∀ μ f, J μ f = FiniteRankEnd.trace
        ⟨(W μ).comp (P.integrated dg μ f).val, (P.integrated dg μ f).property.comp_left _⟩) ∧
      (∀ μ f i (U : V →ₗ[ℂ] (D i).H), (P.integrated dg μ f).val = (D i).incl.comp U →
        J μ f = weightedBlock ((D i).weight μ) (U.comp (D i).incl).toContinuousLinearMap) ∧
      (∀ μ, P.origin μ = 1 → ∀ f,
        let T := Character.finiteRankIntegratedAction dg (P.ρ μ) (P.admissible μ) f
        J μ f = FiniteRankEnd.trace ⟨(W μ).comp T.val, T.property.comp_left _⟩) ∧
      (∀ f, Continuous fun μ => J μ f) ∧
      (∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
        (X : Λ) (f : SchwartzBruhat G), Integrable (fun μ => phase (-X) μ * J μ f) σ) ∧
      ∀ {F : Type*} [AddCommGroup F] [Module ℝ F] {Γ : AddSubgroup F}
        (C : HeightChart G Γ) (ι : RealTorus Γ →+ RealTorus Λ),
        AmbientTwists D P C ι S → (∀ μ ν, W (μ + ι ν) = W μ) ∧ CentralEquivariant C ι J

end Langlands.Stabilization.Local.WeightedPadic
