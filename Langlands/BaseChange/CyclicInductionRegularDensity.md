# Density of the elliptic elements of `GL_m(E)` that are regular in `GL_{md}(F)`

Lean module: `Langlands.BaseChange.CyclicInductionRegularDensity`.

Let `E/F` be a finite extension, `σ : E ≃ₐ[F] E` with `IsCyclicAlgebra σ d`,
`b : Module.Basis (Fin d) F E` and `ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`.
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke Math.
J. 78 (1995), §8.12 (printed p. 178), use test functions on `GL_m(E)` supported near a regular
elliptic element that is regular in `GL_{md}(F)`. This module shows that such elements form an
open set meeting every neighbourhood of every regular elliptic element of `GL_m(E)`.
`IsRegularSemisimple g` means that the characteristic polynomial of `g` is separable, and
`IsRegularElliptic g` that it is separable and irreducible.

## A criterion for regularity in `GL_{md}(F)`

`isRegularSemisimple_restrictionEmbedding_of_trace`: let `h ∈ GL_m(E)` have an irreducible
separable characteristic polynomial and suppose that the only automorphism `τ` of `E/F` with
`τ(tr h) = tr h` is the identity. Then `ι h` is regular semisimple.

Proof. Over `E`, `charpoly(ι h) = ∏_{i<d} charpoly(σ^i(h))`
(`charpoly_restrictionEmbedding_map`). Each factor is irreducible
(`irreducible_charpoly_entrywiseAut_iff`), separable (the image of a separable polynomial under
`σ^i`), monic of degree `m`. Two factors with `i ≠ j` are coprime: an irreducible factor
dividing another of the same degree equals it, and then their coefficients of `X^{m−1}`, which
are `−σ^i(tr h)` and `−σ^j(tr h)` (`charpoly_entrywiseAut_coeff`), agree, so
`σ^{−j} σ^i` fixes `tr h`, hence is `1`, contradicting the injectivity of `i ↦ σ^i` on `i < d`
(`cyclicPowers_injective`). A product of pairwise coprime separable polynomials is separable
(`Polynomial.separable_prod`), and separability descends from `E[X]` to `F[X]`.

## Density

From here on `F` and `E` are nonarchimedean local fields, `E` with the module topology over `F`.

* `isEmbedding_generalLinear_val`: the topology of `GL_n(E)` is induced by the inclusion into
  matrices, because inversion is continuous on invertible matrices
  (`Units.isEmbedding_val_mk'`, `continuousAt_matrix_inv`).
* `eq_one_of_apply_primitive` (private): an automorphism of `E/F` fixing a generator `θ` of `E`
  over `F` is the identity.
* `exists_mem_trace_fixed_eq_one` (`F` of characteristic zero, `0 < n`): every neighbourhood of
  every `g ∈ GL_n(E)` contains an `h` whose trace is fixed by no nontrivial automorphism of
  `E/F`. Take a primitive element `θ` (`Field.exists_primitive_element`) and
  `p(s) = g + s θ · 1` for `s ∈ F`, so `tr p(s) = tr g + n s θ`. For `τ ≠ 1`, `τ` fixes
  `tr p(s)` for at most one `s`, since `τ(tr p(s)) − tr p(s)` changes by `n (s − s') (τθ − θ)`
  and `τθ ≠ θ`, `n ≠ 0`. So the bad parameters form a finite set. For `s ≠ 0` close to `0`
  (the punctured neighbourhoods of `0` in `F` are nontrivial,
  `Langlands.LocalField.nhdsNE_zero_neBot`), `p(s)` lies in the given neighbourhood, is
  invertible and has `s` outside the bad set.
* `isOpen_regularElliptic_restrictionRegular` (`F` of characteristic zero): the set of
  `h ∈ GL_m(E)` with `IsRegularElliptic h` and `IsRegularSemisimple (ι h)` is open. It is the
  intersection of the open regular elliptic set (`isOpen_regularElliptic`) with the preimage
  under the continuous map `ι` of the open regular semisimple set of `GL_{md}(F)`
  (`regularSemisimpleOpenConull`).
* `exists_mem_regularElliptic_restrictionRegular` (`F` of characteristic zero, `0 < m`): every
  neighbourhood `N` of a regular elliptic `g ∈ GL_m(E)` contains an `h` with
  `IsRegularElliptic h` and `IsRegularSemisimple (ι h)`. Apply `exists_mem_trace_fixed_eq_one`
  to the neighbourhood `N ∩ {regular elliptic}` of `g` and then the regularity criterion above.
