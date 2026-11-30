# The completed global pair equation over totally complex fields

## Statement proved

`Langlands.Global.cuspidalPairGlobalFunctionalEquationTC` proves
`Langlands.Global.CuspidalPairGlobalFunctionalEquationTCStatement.{u, uQ}`
(module `Langlands.Global.Factors.CuspidalPairFunctionalEquationTCStatement`).
The theorem has exactly the statement's type. Its two universe parameters `u` and
`uQ` are arbitrary and independent, and it adds no hypothesis.
[Target statement](CuspidalPairFunctionalEquationTCStatement.md)

The statement concerns a totally complex number field `F` with
`[CompactSpace (AdeleQuotient F)]`, a nontrivial unitary additive character `ψ` of
the adeles that is trivial on `F`, and cuspidal realizations `T`, `T'` with
contragredients `Td`, `Td'`. It also takes their spectral presentations `P`, `P'`,
`Pd`, `Pd'` (in universes `u`, `uQ`) with irreducible admissible components. For
these data it asserts:

1. the local data exist. There is a finite pair factor choice. At every complex place
   `ψ` has an additive component, and each of the four realizations has a
   complex-place parameter. The real-place clause has the same form and is vacuous;
2. one finite set `S` of finite places contains the four exceptional sets and
   supports `ψ` (`FiniteAdditiveSupport ψ S`). Every finite factor choice `c` is
   unramified outside `S`. For all archimedean additive components and parameters,
   `c.CompletedEquationHolds S L∞ L∞∨ ε∞` holds, with `L∞`, `L∞∨` and `ε∞` built
   from those data.

## Proof

The proof is the single term

```lean
cuspidalPairFunctionalEquationReductionTC cuspidalPairLocalData
  cuspidalArchimedeanParameterExistenceTC cuspidalPairCompletedEquationTC
```

`cuspidalPairFunctionalEquationReductionTC` (module
`Langlands.Global.Factors.CuspidalPairFunctionalEquationReductionTCProof`) proves
`CuspidalPairFunctionalEquationReductionTCStatement.{u, uQ}` (module
`Langlands.Automorphic.AssociatedFactorTCReductionStatement`). This is the
implication

```lean
CuspidalPairLocalDataStatement.{u, uQ} →
  CuspidalArchimedeanParameterExistenceTCStatement.{u} →
    CuspidalPairCompletedEquationTCStatement.{u, uQ} →
      CuspidalPairGlobalFunctionalEquationTCStatement.{u, uQ}
```

[Reduction](CuspidalPairFunctionalEquationReductionTCProof.md)
The proof supplies its three premises at the same universes `u` and `uQ`:

1. **Local data.** `cuspidalPairLocalData` (module
   `Langlands.Global.Factors.CuspidalPairLocalDataProof`) proves
   `CuspidalPairLocalDataStatement.{u, uQ}`. That statement is not restricted to
   totally complex fields, so it applies to every `F` of the target. It
   provides the following factor data, from the theorems of
   `Langlands.Global.Factors.CuspidalPairFiniteLayer`:
   - *a finite factor choice*, `nonempty_finitePairFactorChoice`. At every finite
     place `v` it takes the canonical component of `ψ` and its self-dual Haar
     measure `Correspondence.localSelfDualHaar`. It also takes the pair
     L-polynomials of the local components of `(P, P')` and of `(Pd, Pd')` at
     `padicField v`, and the pair ε-factor of `(P, P')`;
   - *the archimedean components of `ψ`*,
     `exists_isComplexAdditiveComponent` at the complex places and
     `exists_isRealAdditiveComponent` at the real places;
   - *the common exceptional set*, `exists_isUnramifiedOutside`. This is
     `S = S₀ ∪ P.exceptional ∪ P'.exceptional ∪ Pd.exceptional ∪ Pd'.exceptional`,
     where `S₀` is a finite set supporting `ψ`, from `exists_finiteAdditiveSupport`.
     The union contains the four exceptional sets and supports `ψ`, and every
     finite factor choice is unramified outside it. Outside `S` the two pair
     L-polynomials are the unramified Euler polynomials of the Satake spectra, and
     `ε_v = 1`.

   [Local data](CuspidalPairLocalDataProof.md)
2. **Archimedean parameters.** `cuspidalArchimedeanParameterExistenceTC` (module
   `Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceTCProof`) proves
   `CuspidalArchimedeanParameterExistenceTCStatement.{u}`. Every actual cuspidal
   realization over a totally complex field has a complex standard-module
   parameter at every complex place. The reduction applies this theorem to each of
   `T`, `T'`, `Td` and `Td'`. Its real-place clause is proved by contradiction,
   because a totally complex field has no real place.
   [Archimedean parameters](CuspidalArchimedeanParameterExistenceTCProof.md)
3. **Completed equation.** `cuspidalPairCompletedEquationTC` (module
   `Langlands.Global.Factors.CuspidalPairCompletedEquationTCProof`) proves
   `CuspidalPairCompletedEquationTCStatement.{u, uQ}`. This is the completed
   equation for every admissible finite set of finite places, every finite factor
   choice unramified outside it, and all archimedean components and parameters.
   The reduction applies it to the set `S` of step 1, to the four facts that `S`
   contains the exceptional sets, to the support of `ψ` on `S`, and to each choice
   `c` with its unramifiedness outside `S`.
   [Completed equation](CuspidalPairCompletedEquationTCProof.md)

The reduction assembles the conclusion from these three inputs by logic alone. The
local-data conjunct consists of the factor choice and the additive components of
step 1 and the parameters of step 2. The witness of the existential is `S`. For each
`c`, the completed equation is step 3 at `S` and `c`. Both the premise and the
conclusion write `L∞`, `L∞∨` and `ε∞` with the same formula, so no rewriting is
needed.

## Conventions of the equation

- *Complex places.* At a complex place `v`, the component `aC v` of `ψ` satisfies
  `IsComplexAdditiveComponent ψ v (aC v)`, that is,
  `ψ_v(z) = e^(2πi Tr(aC v · z))`. The ε-factor
  `complexPairEpsilon (dC v) (dC' v) (aC v) ‖aC v‖` is taken at this character with
  the self-dual measure scale `‖aC v‖`, as in
  `CuspidalPairFunctionalEquationStatement.md` §3.
- *Real places.* Over a totally complex field the subtype of real places is empty.
  The functions `aR`, `dR`, `dR'`, `dRd`, `dRd'` on it are therefore unique, their
  pointwise hypotheses hold vacuously, and the real-place products in `L∞`, `L∞∨`
  and `ε∞` equal `1`.
- *Finite places.* The global ε-factor is `∏_(v ∈ S) ε_v(s) · ε∞(s)`. The finite
  factors are those of the factor choice `c`, at the canonical components of `ψ`
  with self-dual measures. Outside `S`, `c.IsUnramifiedOutside S` gives the
  unramified Euler factors and `ε_v = 1`.
- *Contragredient.* `Λ∨` is the completed function of the contragredient pair
  `(Pd, Pd')`. The equation holds off a discrete subset of `ℂ`:
  `Λ(s) = (∏_(v ∈ S) ε_v(s)) ε∞(s) Λ∨(1 - s)`.

## Check

A compilation of this module, with declaration inspection, reported 0 errors and 0
warnings. The theorem has universe parameters `u` and `uQ` and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Provenance: *derived*. The proof combines the Library theorems above. The equation
it proves is the global Rankin–Selberg functional equation of the following
sources, specialized to totally complex base fields. The full correspondence
between the Lean statement and the sources is in
`CuspidalPairFunctionalEquationStatement.md`.

- J. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024),
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`: the global
  L-function (11.23), a product over all places including the archimedean ones,
  and the ε-product (11.24), printed p. 308 (PDF p. 319),
  and the functional equation (11.25) of Theorem 11.7.1, printed p. 309
  (PDF p. 320).
- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`: Theorem 4.1,
  printed p. 219 (PDF p. 222). Its proof, printed pp. 219–220 (PDF pp. 222–223),
  restores the local factors at the places of `S` and completes the partial
  equation with the local functional equations. The completed equation of step 3
  follows this proof, and step 1 supplies its set `S`. The unramified factors
  outside `S` are those of Theorem 3.3, printed p. 215 (PDF p. 218).
