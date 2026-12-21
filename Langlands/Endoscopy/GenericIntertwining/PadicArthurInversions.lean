import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.PadicArrowProduct

/-! # The same-Levi normalizing factor on a p-adic Weyl arrow -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization Aubert.General
open CoTempered.WeylInversions (move)
open RelativeInversions
open scoped Classical Pointwise

universe u v l g t w

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ)
  {k : Kind} {n : ℕ} (L M : Levi k n) (S : Splitting F E ψ)
  (pair : Weight n → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
  (a : Signed n) {ι : Type t} [Fintype ι] (wt : ι → Lattice n) (lam : ι → ℂ)

/-- Use the local factors and measure of the Weyl multiplier in Arthur's formula. -/
def Constants.conventions : Conventions.{u,v} F E := ⟨C.e, C.ε, C.system, ψ, C.μ, C.Φ⟩

/-- The Weyl multiplier for an unramified twist in block coordinates. -/
def arrowAt : ℂˣ :=
  multiplier L M (fun β => conditionalEpsilonValue F C.e C.ε C.system E ψ C.μ.val
    (pair β) (hc β) C.Φ (blockExponent wt β lam + 1 / 2))
    (fun z => ((S.root C.μ (shape L z)).toRank C.e C.ε C.system C.μ).factor) a

/-- The Langlands lambda product times the inverse modified gamma factors
of the weight pairs, written as quotients of local factors. -/
def weylFactor : ℂ :=
  ((∏ z ∈ inverted (labels L) (labels M) a.act,
      ((S.root C.μ (shape L z)).toRank C.e C.ε C.system C.μ).factor : ℂˣ) : ℂ) *
    ∏ β ∈ inverted (positiveWeights L) (positiveWeights M) (move a),
      let s := blockExponent wt β lam
      Langlands.Endoscopy.LocalFactor.pairL F E (pair β) C.Φ s /
        ((conditionalEpsilonValue F C.e C.ε C.system E ψ C.μ.val (pair β) (hc β) C.Φ s : ℂ) *
          Langlands.Endoscopy.LocalFactor.pairL F E (pair β) C.Φ (1 + s))

end PadicClassical

open PadicClassical

/-- Compare the actual same-Levi factor with the Weyl normalization when the
standard nilradical weights and the separating root Levi partition are known. -/
def PadicArthurInversionsStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} {K : Type l} [Field K] {G : Type g} [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] {κ : Type w} (std : κ → Parabolic G)
    (U : Frame k n K G) (L M : Levi k n) (i j : κ) (x : Lift (std i) (std j)) (a : Signed n),
    U.Faithful → M.Standard → L.Relative M a → U.read x.rep = matrix k K a →
    nilradicalWeights U L (std i).P = positiveWeights L →
    nilradicalWeights U M (std j).P = positiveWeights M →
    WeightPartition std (std i).M U L →
    nilradicalWeights U L (std i).P \ nilradicalWeights U L x.pullback.P =
      inverted (positiveWeights L) (positiveWeights M) (move a) ∧
    ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
      {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ) (S : Splitting F E ψ)
      (pair : Weight n → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
      {ι : Type t} [Fintype ι] (wt : ι → Lattice n),
      arrowAt C L M S pair hc a wt 0 = arrow C L M S pair hc a ∧
      ∀ lam : ι → ℂ, normalizingFactor std (std i).M C.conventions
        (frameWeightData U L wt pair hc) lam (std i).toLevi x.pullback =
          (arrowAt C L M S pair hc a wt lam : ℂ) * weylFactor C L M S pair hc a wt lam

end Langlands.Endoscopy.GenericIntertwining
