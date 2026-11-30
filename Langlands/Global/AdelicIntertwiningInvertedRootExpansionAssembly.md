# Inverted-root expansion of intertwining operators from continuation and cocycle inputs

Module `Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly`. It proves that
`Langlands.Global.IntertwiningInvertedRootExpansionStatement` (module
`Langlands.Global.AdelicIntertwiningInvertedRootExpansionStatement`) follows from two
propositions:

- `IntertwiningMeromorphicContinuationStatement` (module
  `Langlands.Global.AdelicIntertwiningContinuationStatement`): `M(w, λ)φ` agrees on the regular
  region with finite sums `∑ i, coeff i λ • ψ i`, with `ψ i` automorphic for the target and
  meromorphic coefficients;
- `IntertwiningCocycleStatement` (module `Langlands.Global.AdelicIntertwiningCocycleStatement`):
  for any such expansions of `M(w, λ)φ`, `M(w', μ)ψ i` and `M(w'w, λ)φ`, the relation
  `M(w'w, λ) = M(w', wλ) M(w, λ)` holds on the common domains.

The decomposition into elementary steps with inverted step roots is the theorem
`intertwiningInvertedElementaryChain` (module
`Langlands.Global.AdelicIntertwiningInvertedElementaryChain`), used directly. The module does
not prove either of the two propositions, so it does not prove
`IntertwiningInvertedRootExpansionStatement` by itself.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`,
§8.6, pp. 225–226 (TeX `1911.02342.tex` lines 3517–3523): the operator of an elementary
symmetry `s_α` depends only on `⟨λ, α^∨⟩`; decomposing `w` into elementary symmetries
(Mœglin–Waldspurger I.1.8) and using the multiplicativity of intertwining operators
(Mœglin–Waldspurger II.1.6, Bernstein–Lapid Theorem 2.3 (5)), the singularities of `M(w, λ)`
are of the form `⟨λ, β^∨⟩ = c` with `β ∈ Φ_P` and `wβ < 0`. The proof below is this argument
carried out in finite bases, along the chain of `intertwiningInvertedElementaryChain`, whose
step roots, pulled back along the partial composites, are roots inverted by `w` (not
necessarily all of them).

## Lemmas on poles

In the namespace `Langlands.Analysis.Meromorphic`, for linear forms `L β` on a complex vector
space, a set `R` of allowed indices and a domain `D`:

- `IsRootFactorOn.hasRootHyperplanePoles`: a root factor on `D` (`IsRootFactorOn`, module
  `Langlands.Analysis.Meromorphic.RootFactorization`) has poles along the hyperplanes of the
  forms `L β`, `β ∈ R`. An entire factor has none (`hasRootHyperplanePoles_of_differentiable`);
  a factor invariant under the kernel of one `L β` has them by the one-variable criterion
  `hasRootHyperplanePoles_of_kernel_invariant` (module
  `Langlands.Analysis.Meromorphic.RootHyperplanePoles`).
- `HasRootFactorizationOn.hasRootHyperplanePoles`: a function agreeing on `D` with a finite sum
  of finite products of root factors has poles along the same hyperplanes
  (`HasRootHyperplanePoles.finset_prod`, `HasRootHyperplanePoles.finset_sum`,
  `HasRootHyperplanePoles.congr`).

These are the factor-level steps of the proof of `intertwiningRootFactorizationReduction`
(module `Langlands.Global.AdelicIntertwiningRootFactorizationReduction`), stated separately.

## `IntertwiningInvertedRootExpansionAssemblyStatement`

The implication
`IntertwiningMeromorphicContinuationStatement.{u} → IntertwiningCocycleStatement.{u} →
IntertwiningInvertedRootExpansionStatement.{u}`.

## Theorem: `intertwiningInvertedRootExpansion_of_inputs`

`intertwiningInvertedRootExpansion_of_inputs :
IntertwiningInvertedRootExpansionAssemblyStatement.{u}`.

Proof, as implemented. Fix the data of `IntertwiningInvertedRootExpansionStatement`: the
standard family `fam`, `K` with `h₀`, the indices `I'`, `J`, the normalizer point `n` with
`c` and the Weyl conjugation `hW`, the retraction `π`, and `φ'` automorphic along `P_{I'}`.
Write `hK = fam.isIwasawaCompact_of_minimal h₀` for the Iwasawa coverage of every standard
parabolic, and `hcalc = adelicDifferentialCommutator_of_smooth F G hsmooth`, so that
`fam.IsAutomorphicOn hsmooth Kinf rho J` is `IsAutomorphicFunctionOn F G hsmooth hcalc` for
`U_J(𝔸)M_J(F)`.

1. **Chain.** `intertwiningInvertedElementaryChain` applied to `fam`, `K`, `hK`, `I'`, `J`,
   `n`, `c` and `π` gives the chain `J' = Fin.cons I' Js` with `J' m = J`, the steps
   `(ws t, cs t)`, the partial composites `(W t, C t)`, the retractions `πs t`, for each step
   the invariance of the step operator under the kernel of the root form of a root `α_t` and
   a root `β_t ∈ fam.invertedRoots I' n` whose kernel is carried into that of `α_t` by the
   Weyl parameter map of `(W t, C t)`, and the identity of the operator of `(n, c, π)` with that
   of `(W m, C m, πs m)` on the regular region, for functions left invariant under
   `U_{I'}(𝔸)M_{I'}(F)`.
2. The parameter spaces of the standard parabolics are finite-dimensional
   (`ParabolicRootPresentation.rationalCharacters_free_finite`). By induction on `t`, every
   `(W t, C t)` is a Weyl conjugation from `P_{I'}` to `P_{J' t}` (`isWeylConjugation_one_id`,
   `AdelicGroupPoints.IsWeylConjugation.comp`).
3. **Induction along the chain.** For every `t` and every `ψ` automorphic along `P_{I'}`, the
   family `μ ↦ M(W t, C t, πs t)(ψ)(μ)` has a root factorized expansion
   (`HasRootFactorizedExpansion`, module `Langlands.Analysis.Meromorphic.RootFactorizedExpansion`)
   for the root forms of `fam.rootPresentation I'`, the allowed set `fam.invertedRoots I' n`,
   the regular regions of `fam.rootPresentation I'`, and functions automorphic along
   `P_{J' t}`. This is the induction of `intertwiningRootFactorization_of_inputs` (module
   `Langlands.Global.AdelicIntertwiningRootFactorizationAssembly`) with the allowed set
   restricted to the inverted roots:
   - `t = 0`: the identity operator returns `ψ`
     (`IsIwasawaCompact.intertwiningOperator_one_self`), and `hasRootFactorizedExpansion_of_eq`
     applies.
   - `t → t + 1`: `HasRootFactorizedExpansion.step` with `We` the linear equivalence equal to
     `weylParameter (fam.l I') (C t) (πs t)` (`exists_weylParameter_linearEquiv`), `α` the root
     form of `α_t`, the regular regions of `fam.rootPresentation (J' t)` with the open sets of
     `exists_isOpen_regular_and_translate`, the transport through `β_t ∈ fam.invertedRoots I' n`
     (this is where the inverted roots enter), the induction hypothesis,
     `IntertwiningMeromorphicContinuationStatement` for the step operators and for the
     composite `(W (t+1), C (t+1))`, the invariance clause of the chain, and
     `IntertwiningCocycleStatement` for the composition rule, after rewriting the composite with
     `W (t+1) = ws t * W t` and `C (t+1) = cs t ≫ C t`.
4. **Conclusion.** At `t = m` and `ψ = φ'` the expansion gives `k`, functions `Φ i` automorphic
   along `P_{J' m}`, hence along `P_J` by `J' m = J`, coefficients `coeff i` meromorphic in
   coordinates on `D`, a bound `R₀` with agreement on the `R₀`-regular region, and root
   factorizations of the `coeff i` on `D` for the inverted roots. The latter give the poles
   along the hyperplanes of the inverted roots
   (`HasRootFactorizationOn.hasRootHyperplanePoles`). For `μ` that is `max R₀ Rid`-regular, the
   identity clause of the chain (with the invariance of `φ'` under `U_{I'}(𝔸)M_{I'}(F)`, the
   first component of its automorphy) and the expansion give
   `M(n, μ) φ' (g) = ∑ i, coeff i μ * Φ i g`.

The proof uses the two propositions, the Library modules named above and Mathlib. Its axioms
are `propext`, `Classical.choice` and `Quot.sound`.
