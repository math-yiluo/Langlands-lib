# Admissibility from integral invariants of a polynomial module

This module proves a finiteness criterion for modules over a symmetric algebra with a compatible
action of a compact group. It is the commutative-algebra half of the proof of
`CentralCharacterAdmissibilityStatement` in `CentralCharacterAdmissibilityProof`.

## Main results

- `finiteDimensional_of_isIntegral_lsmul`: let `N` be a finite module over a finitely generated
  commutative `ℂ`-algebra `B`. If every `b ∈ B` acts on `N` by an operator integral over `ℂ`,
  then `N` is finite-dimensional. The image `C` of `B` in `End_ℂ(N)` is a finitely generated
  algebra whose generators are integral, so `C` is finite over `ℂ`. `N` is finite over `C`, hence
  over `ℂ`.
- `isAdmissibleGKModule_of_isIntegral_invariants` (**admissibility from integral invariants**).
  The setting:
  - a compact group `K` acts on a finite-dimensional complex space `L`, with continuous matrix
    coefficients;
  - `P` is a module over `S(L)` through `Φ : S(L) → End_ℂ(P)`, finite over `S(L)`;
  - `K` acts on `P` with continuous finite orbits, compatibly with the induced action on `S(L)`.

  If every `K`-invariant element of `S(L)` acts on `P` by an operator integral over `ℂ`, then
  every irreducible finite-dimensional continuous representation of `K` occurs in `P` with
  finite multiplicity (`IsAdmissibleGKModule`).

## Proof of the criterion

Choose a basis of `L`, which identifies `S(L)` with a polynomial ring carrying the induced
representation of `K`. The induced representation is multiplicative, homogeneous and semisimple
(`induced_multiplicative`, `induced_isHomogeneous`, `isSemisimple_induced`). Fix a
finite-dimensional continuous representation `τ` of `K` on `ℂ^d`. Let `N` be the `K`-invariant
linear maps from the double dual `(ℂ^d)^{**}` to `P` (`invariantSubmodule` of the representation
`linHom` of `K` on these maps). `K` acts on them with continuous finite orbits, and the
polynomial ring acts on them through `P`.

1. The algebra of invariants `S(L)^K` is finitely generated (`invariantSubalgebra_fg`, Hilbert's
   finiteness theorem through the Reynolds operator).
2. `N` is a finite module over `S(L)^K` (`moduleFinite_invariantSubmodule`). Indeed, the space of
   linear maps `(ℂ^d)^{**} → P` is finite over the Noetherian polynomial ring, and its
   `K`-action is semisimple.
3. Every element of `S(L)^K` acts on `N` integrally over `ℂ`. Its action on `P` is integral and
   commutes with `K`. So `finiteDimensional_of_isIntegral_lsmul` makes `N` finite-dimensional.
4. The `K`-intertwiners `ℂ^d → P` inject into `N` through the evaluation isomorphism
   `ℂ^d ≅ (ℂ^d)^{**}`. So the space of intertwiners is finite-dimensional.
