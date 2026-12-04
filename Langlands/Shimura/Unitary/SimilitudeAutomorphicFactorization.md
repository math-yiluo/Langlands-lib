# Factorization `π_∞ ⊗ π_f` inside a realized `L²` summand of `GG`

This module has an abstract part about multiplicity spaces of
`(𝔤, K)`-modules and an application to the similitude group `GG` of
central simple algebra data `D` with Harris signature charts `C`.

## Abstract part

In the namespace `Langlands.Automorphic.PlaceComponent`, let `V` be a
complex vector space with a representation `κ` of a group `K` and a Lie
action `π` of a complex Lie algebra `𝔤`, let `W` and `M` be subspaces
stable under both (`IsStable κ π`), and let `σ` be a representation of a
group `G` on `V` that commutes with every `κ(k)` and `π(X)` (hypotheses
`hσκ`, `hσπ`) and preserves `M` (`hMσ`).

* `multiplicity hW hM` is the space of linear maps `f : W → M` with
  `f(k · w) = k · f(w)` and `f(X · w) = X · f(w)` for the restricted actions
  (`GKTensorEvaluation.Multiplicity` of `restrictCompact`, `restrictLie`).
* `restrictRepresentation hMσ` is the restriction of `σ` to `M`.
* `comp_mem_gkHoms`: composing such an `f` with `σ(g)` on `M` gives again
  such a map.
* `multiplicityAction hW hM hMσ hσκ hσπ` is the representation of `G` on
  `multiplicity hW hM` by `g · f = σ(g) ∘ f` (`multiplicityAction_apply`).
* `tensorEvaluation hW hM : W ⊗ multiplicity hW hM → V` is `w ⊗ f ↦ f(w)`
  (`tensorEvaluation_tmul`); its values lie in `M`
  (`tensorEvaluation_mem`).
* `tensorEvaluation_compact`, `tensorEvaluation_lie`,
  `tensorEvaluation_finite`: the evaluation intertwines `κ(k) ⊗ 1` with
  `κ(k)`, `π(X) ⊗ 1` with `π(X)`, and `1 ⊗ (g · -)` with `σ(g)`.
* `tensorEvaluation_injective`: if `(restrictCompact hW, restrictLie hW)`
  satisfies `GKModuleDensity.Hyp` (irreducible, admissible, locally finite,
  weakly continuous; here the group `K` is in addition equipped with a
  topology, `[TopologicalSpace K]`), the evaluation is injective.
* `nontrivial_multiplicity hW hM hWM hW0`: if `W ≤ M` and `W ≠ 0`, the
  multiplicity space is nonzero (it contains the inclusion `W → M`).

## Application to `GG`

In the namespace `Langlands.Shimura.CentralSimpleUnitaryData`, in the setting
of `exists_isIrreducible_isAdmissible_automorphicFormsRealization`
(`Langlands.Shimura.Unitary.SimilitudeAutomorphicIrreducibleComponent`): `D`
a division datum (`hD : D.IsDivision`) under Harris's rank alternative `hr`,
`GG = D.rationalGroupScheme` connected reductive, `K₀` a maximal compact
subgroup of `GG(𝔸)` with archimedean part `D.infiniteArchimedeanCompact C`,
`rho : GG → GL_N` a matrix representation with `N > 0` that is a closed
immersion of group schemes (`hrho : IsClosedSubgroup rho`, from
`Langlands.GroupScheme.Reductive.Basic`; closed image alone does not suffice,
for instance the trivial representation `GG → GL_1` has closed image `{1}`
but is not a closed immersion), `hsmooth : SmoothOfRelativeDimension d` for
the structure morphism of `GG`, and `V` an irreducible closed
subrepresentation of `L²(A_G GG(ℚ) \ GG(𝔸))` for the canonical measure.

* `exists_gkTensor_automorphicFormsRealization`: there is an injective
  linear map `Ψ` from the finite vectors `V ⊓ canonicalL2FiniteSubmodule hG K₀`
  to the automorphic forms `D.automorphicForms C` such that `Ψ w` represents
  `w` almost everywhere and `GG(𝔸_f)` acts compatibly with the `L²` right
  translation, together with
  - a complex vector space `V_∞` (in `Type`) with a representation `ρ_∞` of
    `K_∞ = D.archimedeanCentralizer C` and a Lie action `π_∞` of
    `𝔤_ℂ = D.complexLieAlgebra`, satisfying
    `(D.archimedeanPair C).IsGKModule ρ_∞ π_∞`, `IsIrreducibleGKModule ρ_∞ π_∞`
    and `IsAdmissibleGKModule ρ_∞`;
  - a nonzero complex vector space `V_f` (in `Type`) with a representation
    `π_f` of `GG(𝔸_f)`;
  - an injective linear map `Ξ : V_∞ ⊗ V_f → D.automorphicForms C` with
    `Ξ ∘ (ρ_∞(k) ⊗ 1) = k · Ξ`, `Ξ ∘ (π_∞(x) ⊗ 1) = R(x) ∘ Ξ`,
    `Ξ ∘ (1 ⊗ π_f(h)) = h · Ξ` for `k ∈ K_∞`, `x ∈ 𝔤_ℂ`, `h ∈ GG(𝔸_f)`, and
    image contained in the image of `Ψ`.

These are the conditions of `D.IsCohomologicalAutomorphicFinitePart`
(`Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`) other than the
cohomology condition, for complex coefficients (the space `V_f` is over `ℂ`;
the predicate tensors a representation over a subfield `L` with `ℂ`).

## Proof

*Abstract part.* Composition with `σ(g)` preserves the intertwining
conditions because `σ(g)` commutes with `κ` and `π` on `M`. The evaluation is
`M.subtype ∘ GKTensorEvaluation.evaluation`, and its intertwining properties
are the Library lemmas `GKTensorEvaluation.evaluation_compact` and
`GKTensorEvaluation.evaluation_lie`; the `σ`-compatibility holds on pure
tensors by definition. Injectivity is
`GKTensorEvaluation.evaluation_injective`, which rests on Schur's lemma and
Jacobson density for irreducible admissible `(𝔤, K)`-modules
(`Langlands.Representation.Archimedean.GKModuleDensity`).

*Application.* Take `Ψ` and `W` from
`exists_isIrreducible_isAdmissible_automorphicFormsRealization`, `M` the
image of `Ψ`, `κ` the action of `K_∞`, `π` the action of `𝔤_ℂ`, and `σ` the
action of `GG(𝔸_f)`, which commutes with both
(`automorphicFiniteAction_automorphicKAction`,
`automorphicFiniteAction_automorphicLie_apply`). Put `V_∞ = W` with the
restricted actions and `V_f` the multiplicity space with
`multiplicityAction`. The `(𝔤, K_∞)`-module conditions on `W` are
`isGKModule_restrict` (`Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule`);
irreducibility and admissibility come from `PlaceComponent.IsIrreducible` and
`PlaceComponent.IsAdmissible` through the Library lemmas
`PlaceComponent.isIrreducibleGKModule_restrict` and
`PlaceComponent.isAdmissibleGKModule_restrict`; local finiteness is the
finiteness of `K_∞`-orbit spans and weak continuity is the continuity clause
of `isGKModule_restrict`. These give `GKModuleDensity.Hyp`, hence
injectivity of `Ξ = tensorEvaluation`.
