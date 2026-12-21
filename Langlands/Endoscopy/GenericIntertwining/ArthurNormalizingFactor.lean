import Langlands.Endoscopy.GenericIntertwining.RootFactorProduct
import Langlands.Endoscopy.Parameter.GammaClass
import Langlands.LocalFactor.CommonClosureCoherence

/-! # Arthur's normalizing factors from Weil–Deligne data

Arthur's normalizing factor (2.3.3) is
`r_{Q'|Q}(φ_λ) = L(0, ρ^∨_{Q'|Q} ∘ φ_λ) δ(ρ^∨_{Q'|Q} ∘ φ_λ, ψ_F)⁻¹ L(1, ρ^∨_{Q'|Q} ∘ φ_λ)⁻¹`
with `δ(ρ, ψ) = ε(0, ρ, ψ) ε(1/2, ρ, ψ)⁻¹` ((2.3.1)), where `ρ_{Q'|Q}` is the adjoint action
of `ᴸM` on `n̂_{Q'} / (n̂_{Q'} ∩ n̂_Q)` and `ρ^∨_{Q'|Q}` its contragredient. The quotient is the
direct sum, over the root Levi subgroups `L ⊋ M` separating `Q` and `Q'`, of `n̂_{Q'} ∩ 𝔩̂`.
In such an `L` the parabolic subgroups `Q ∩ L` and `Q' ∩ L` are opposite. The invariant form
on the dual Lie algebra therefore identifies the contragredient of `n̂_{Q'} ∩ 𝔩̂` with
`n̂_Q ∩ 𝔩̂`. So `ρ^∨_{Q'|Q}` is the direct sum of the weight spaces of the dual weights `β` of
`n̂_Q ∩ 𝔩̂` over the separating `L`. Since `L` and `ε` are multiplicative in direct sums,
`r_{Q'|Q}(φ_λ)` is a `rootFactorProduct` of products of rank-one factors over weights.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.CommonClosureSpectral
open _root_.Langlands.LocalFactor.NonabelianSystem

universe u v g w z t

namespace ArthurNormalization

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- The conventions for the local factors: a reciprocity family `e` with a local-constant
system `ε` satisfying `IsSystem` (which determine the epsilon factors), an additive
character `ψ` with its self-dual Haar measure `μ`, and a geometric Frobenius `Φ`. -/
structure Conventions where
  e : ReciprocityFamily F
  ε : Assignment.{u,v} F
  hε : IsSystem F e ε
  ψ : AdditiveCharacter F E
  μ : SelfDualMeasure F E ψ
  Φ : GeometricFrobenius F E

/-- Weight data for the normalizing factors of a Levi subgroup `M` of `G`, with dual weights
in a type `W` and twist parameters `λ : ι → ℂ`:
* `weights L H` is the finite set of dual weights `β` of `n̂_H ∩ 𝔩̂`, for a root Levi
  subgroup `L ⊋ M` and a parabolic subgroup `H` of `L` with Levi factor `M`;
* `pair β` is the continuous Weil–Deligne pair `ρ_β ∘ φ`, the adjoint action of the
  parameter on the `β`-weight space of the dual Lie algebra;
* `exponent β λ` is the exponent `s` with `ρ_β ∘ φ_λ = (ρ_β ∘ φ) ⊗ |·|^s`.
The structure records the data only: that `weights`, `pair` and `exponent` are those of a
given parameter and model is a property of the data, not part of the structure. -/
structure WeightData (G : Type g) [Group G] (W : Type z) (ι : Type t) where
  weights : Subgroup G → Subgroup G → Finset W
  pair : W → Pair.{u,v} F E
  cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous
  exponent : W → (ι → ℂ) → ℂ

variable {F E}

/-- Arthur's rank-one factor `L(0, ρ_s) δ(ρ_s, ψ)⁻¹ L(1, ρ_s)⁻¹` for `ρ_s = A ⊗ |·|^s`, where
`δ(ρ, ψ) = ε(0, ρ, ψ) ε(1/2, ρ, ψ)⁻¹`. Since `L(s', ρ_s) = L(s' + s, A)` and
`ε(s', ρ_s, ψ) = ε(s' + s, A, ψ)`, it is
`L(s, A) ε(s + 1/2, A, ψ) ε(s, A, ψ)⁻¹ L(1 + s, A)⁻¹`. -/
def rankOneFactor (C : Conventions.{u,v} F E) (A : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (s : ℂ) : ℂ :=
  Langlands.Endoscopy.LocalFactor.pairL F E A C.Φ s *
      (conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ (s + 1 / 2) : ℂ) /
    ((conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ s : ℂ) *
      Langlands.Endoscopy.LocalFactor.pairL F E A C.Φ (1 + s))

/-- Equivalent pairs have the same rank-one factor. -/
theorem rankOneFactor_eq_of_equiv (C : Conventions.{u,v} F E) {A B : Pair.{u,v} F E}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (f : WeilDeligneRepresentation.Equiv A B) (s : ℂ) :
    rankOneFactor C A hA s = rankOneFactor C B hB s := by
  unfold rankOneFactor
  rw [Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E f,
    conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε E C.ψ C.μ.val hA hB f,
    conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε E C.ψ C.μ.val hA hB f]

variable {G : Type g} [Group G] [TopologicalSpace G] {κ : Type w} {W : Type z} {ι : Type t}

/-- The rank-one factor `r^L_{H'|H}(φ_λ)` of the root Levi subgroup `L`, for opposite
parabolic subgroups `H, H'` of `L` with Levi factor `M`: the product of Arthur's rank-one
factors over the dual weights of `n̂_H ∩ 𝔩̂`, the weights of the contragredient of the adjoint
action on `n̂_{H'} ∩ 𝔩̂`. -/
def leviFactor (C : Conventions.{u,v} F E) (D : WeightData.{u,v} F E G W ι) (lam : ι → ℂ)
    (L H _H' : Subgroup G) : ℂ :=
  ∏ β ∈ D.weights L H, rankOneFactor C (D.pair β) (D.cont β) (D.exponent β lam)

/-- Arthur's normalizing factor `r_{Q'|Q}(φ_λ)` for parabolic decompositions `Q, Q'` with
Levi factor `M`, as the argument `Q Q'` (the order of `SameLeviFamily`): the product over
the root Levi subgroups `L` separating `Q` and `Q'` of `r^L_{Q'∩L|Q∩L}(φ_λ)`. -/
def normalizingFactor (std : κ → Parabolic G) (M : Subgroup G) (C : Conventions.{u,v} F E)
    (D : WeightData.{u,v} F E G W ι) (lam : ι → ℂ) (Q Q' : LeviParabolic M) : ℂ :=
  rootFactorProduct std M (leviFactor C D lam) Q Q'

end ArthurNormalization

end Langlands.Endoscopy.GenericIntertwining
