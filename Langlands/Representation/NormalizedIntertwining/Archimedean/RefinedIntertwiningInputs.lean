import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint
import Langlands.Representation.Archimedean.RealLeviSlices

/-!
# Inputs for refining the blocks of archimedean normalized operators

Two facts used in Mœglin–Waldspurger's comparison (1989, §I.11, p. 641) of the normalized
operators of a family of blocks with those of a refinement of the blocks, which the Library
states as `RefinedIntertwiningAtPointStatement`. This module states them for `GL_n(ℝ)` and
`GL_n(ℂ)` and does not prove them:

* `ProductParameterStatement`: the Langlands parameter of an irreducible admissible block
  `π ≅ δ_1[v_1] × ⋯ × δ_r[v_r]` with irreducible admissible `δ_j` exists and is, up to order,
  the union of the parameters of the `δ_j` twisted by `|·|^{v_j}` (MW, §I.2 (5), p. 609);
* `RefinedPullbackStatement`: induction in stages pulls back a refined meromorphic presentation
  to the coarse blocks when its denominator is nonzero somewhere on the affine refinement image.
  If the refined presentation gives the standard intertwining integral for a Haar measure,
  the pullback gives the coarse integral for the same measure (MW, §I.11, p. 641).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Langlands parameters of products -/

/-- The twist of a real parameter block by `|·|^v`: `RealLeviSlices.twistBlock v`. -/
def realBlockTwist (v : ℝ) (x : realParameterSystem.Param) : realParameterSystem.Param :=
  RealLeviSlices.twistBlock v x

/-- The twist of a complex parameter block `z ↦ (z / ‖z‖)^l ‖z‖^{2t}` by
`|z|_ℂ^v = ‖z‖^{2v}`: the character with weight `l` and exponent `t + v`. -/
def complexCharacterTwist (v : ℝ) (x : complexParameterSystem.Param) :
    complexParameterSystem.Param :=
  characterOfParams x.weight (x.exponent + v)

/-- For the archimedean data `S` and the twist `tw v` of parameter blocks by `|·|^v`: let
`π ≅ δ_1[v_1] × ⋯ × δ_r[v_r]` (`IsProductPresentation π C δ v`) be irreducible and admissible,
with irreducible admissible blocks `δ_j`, and let `ds j` be a Langlands parameter of `δ_j`
for every `j`. Then `π` has a Langlands parameter, and every Langlands parameter of `π` is a
reordering of the concatenation of the lists `(ds j).map (tw (v j))`. -/
def ProductParameterFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
    (tw : ℝ → S.Param → S.Param) : Prop :=
  ∀ (n : ℕ) (π : Block F n) (C : BlockShape n) (δ : Blocks F C) (v : Fin C.length → ℝ),
    π.IsIrreducibleAdmissible → (∀ j, (δ j).IsIrreducibleAdmissible) →
    IsProductPresentation π C δ v →
    ∀ ds : Fin C.length → List S.Param, (∀ j, S.IsParameter (δ j) (ds j)) →
      (∃ es, S.IsParameter π es) ∧
        ∀ es, S.IsParameter π es → es.Perm (List.ofFn fun j => (ds j).map (tw (v j))).flatten

/-- Langlands parameters of irreducible products, for `GL_n(ℝ)` and for `GL_n(ℂ)`. -/
def ProductParameterStatement : Prop :=
  ProductParameterFor ℝ realParameterSystem realBlockTwist ∧
    ProductParameterFor ℂ complexParameterSystem complexCharacterTwist

/-! ### Pulling families back along induction in stages -/

/-- Over `F`: let every block `π_i` be irreducible and admissible, with a presentation
`π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]` by irreducible admissible blocks
`δ_{i,j}`; let `D` be the flattened blocks, `t s` the parameter `s_i + v_{i,j}` at `δ_{i,j}`,
and `τ = refinedPermutation B C σ`. Then there are bijective maps of `(𝔤, K)`-modules
`T₁ s : I(π, s) → I(D, t s)` and `T₂ s : I(σπ, σs) → I(τD, τ(t s))` for every `s` such that
every meromorphic family `P'` of maps `I(D, t') → I(τD, τt')` whose denominator does not
vanish identically on the image of `t` pulls back to a meromorphic family `P` of maps
`I(π, s) → I(σπ, σs)` with `P.den s = P'.den (t s)` and
`T₂ s ∘ P.num s = P'.num (t s) ∘ T₁ s`; if `P'` presents `M(τ, D, ·)` for a Haar measure `μ`,
then `P` presents `M(σ, π, ·)` for `μ`. -/
def RefinedPullbackFor (F : Type) [RCLike F] [MeasurableSpace F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (C : BlockRefinement B)
    (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    (∀ i j, (δ i j).IsIrreducibleAdmissible) →
    (∀ i, IsProductPresentation (π i) (C i) (δ i) (v i)) →
    ∀ σ : Equiv.Perm (Fin B.length),
    let e := B.flattenBlockEquiv C
    let D : Blocks F (B.flatten C) := fun j => δ (e.symm j).1 (e.symm j).2
    let t : (Fin B.length → ℂ) → Fin (B.flatten C).length → ℂ :=
      fun s j => s (e.symm j).1 + ((v (e.symm j).1 (e.symm j).2 : ℝ) : ℂ)
    let τ := refinedPermutation B C σ
    ∃ (T₁ : ∀ s, InducedMap π s D (t s))
      (T₂ : ∀ s, InducedMap (permutedBlocks σ π) (permutedParameter σ s)
        (permutedBlocks τ D) (permutedParameter τ (t s))),
      (∀ s, Function.Bijective (T₁ s).1) ∧ (∀ s, Function.Bijective (T₂ s).1) ∧
      ∀ P' : MeromorphicFamily D (permutedBlocks τ D) id (permutedParameter τ),
        (∃ s, P'.den (t s) ≠ 0) →
        ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
          (∀ s, P.den s = P'.den (t s)) ∧
          (∀ s f, (T₂ s).1 ((P.num s).1 f) = (P'.num (t s)).1 ((T₁ s).1 f)) ∧
          ∀ μ : AdditiveHaarMeasure F, IsUnnormalizedPresentation μ τ D P' →
            IsUnnormalizedPresentation μ σ π P

/-- Pulling families back along induction in stages, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def RefinedPullbackStatement : Prop :=
  RefinedPullbackFor ℝ ∧ RefinedPullbackFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
