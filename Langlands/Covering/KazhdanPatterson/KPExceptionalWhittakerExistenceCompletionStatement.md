# Corollary II.2.6 of Kazhdan–Patterson at the completions of a totally imaginary field

The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionStatement`
states the proposition `KPExceptionalWhittakerExistenceCompletionStatement`: Corollary II.2.6 of
D. A. Kazhdan and S. J. Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2,
p. 127) over the completion \(K_v\) of a totally imaginary number field \(K\) containing a
primitive \(n\)-th root of unity at a finite place \(v\). The module states the proposition and
does not prove it.

## The statement

The proposition quantifies over

- a number field `K` that is totally complex (`NumberField.IsTotallyComplex K`), a positive
  integer `n` and `hζ : (primitiveRoots n K).Nonempty`;
- a finite place `v : HeightOneSpectrum (𝓞 K)`; the local field is
  \(K_v\) = `(HeightOneSpectrum.adicAbv K v).Completion`, with the Library's instances for
  completions at finite places;
- `r : ℕ` (the group is \(\mathrm{GL}_{r+1}(K_v)\)) and a pairing `H` equal to the arithmetic
  Hilbert norm-residue symbol of \(K_v\), `kpFinitePlaceArithmeticPairing hζ v`, or to its inverse;
  `kpFinitePlaceArithmeticPairing hζ v` is `KTheory.hilbertNormResiduePairing` of \(K_v\), with
  the proof `primitiveRoots_finitePlaceCompletion_nonempty hζ v` that \(K_v\) contains a primitive
  \(n\)-th root of unity;
- the twisting parameter `c : ℤ`, the centrality proof `hc` of the Steinberg kernel and a
  character `ψ` of that kernel sending each torus defect to the value of `H⁻¹`, exactly as in
  `KPExceptionalWhittakerExistenceStatement`;
- the cover `σ = steinbergKPCocycle hc ψ n _ _ H c` and every proof `hσ` that its cocycle on the
  diagonal torus is `torusPairing H c`.

Its conclusion is `KPExceptionalWhittakerExistenceAtCover σ H c _ _ hσ`, the predicate of
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`: for every local
splitting, faithful coefficient character, exceptional inducing datum, lift of the longest
permutation, Haar measure, intertwiner given by the standard integral and nontrivial additive
character, the space of Whittaker functionals on the image of the intertwiner (the exceptional
representation \(V_0(\omega')\)) is nonzero when
\(N = \)`kpFreeDotOrbitImageCount (r + 1) n c` is positive and has dimension \(1\) when \(N = 1\).
The proofs that \(n \neq 0\) in \(K_v\) and that every \(n\)-th root of unity of \(K_v\) has
exponent dividing \(n\) are `kpFinitePlace_natCast_ne_zero v` and
`kpFinitePlace_rootsOfUnity_pow v`.

The binders after `K`, `n`, `hζ` and `v` are those of `KPExceptionalWhittakerExistenceStatement`
at the local field \(K_v\), with `primitiveRoots_finitePlaceCompletion_nonempty hζ v` for its
hypothesis on roots of unity. Mathematically the proposition is therefore the case of
`KPExceptionalWhittakerExistenceStatement` in which the local field is such a completion; the
module does not prove this comparison.

## Relation to the source

Kazhdan and Patterson deduce Corollary II.2.6 for a local field \(F\) from Theorems I.3.5
(p. 79) and II.2.5 (p. 122). When \(|n|_F = 1\), Theorem I.3.5 gives both conclusions
directly. This includes every field of positive characteristic \(p\) in the corollary, since
the existence of a primitive \(n\)-th root of unity implies \(p \nmid n\).

When \(|n|_F \ne 1\), the global argument uses a realization of \(F\) as a finite completion
\(k_v\) of a totally imaginary number field \(k\) containing the \(n\)-th roots of unity. To
apply Theorem II.2.5, the exceptional representation at \(v\) must occur as a local
component of an exceptional automorphic representation of the \(n\)-fold cover of
\(\mathrm{GL}_r\) over the adeles of \(k\). The theorem gives two implications.

- (a) if the local exceptional representations have a nonzero Whittaker functional at every
  place \(w\) with \(|n|_w = 1\), then the Whittaker coefficient of the residue \(\theta\) is not
  zero;
- (b) if they have a one-dimensional space of Whittaker functionals at every place \(w\) with
  \(|n|_w = 1\), then the same holds at every place.

Theorem I.3.5 gives the dimension \(N\) at the finite places \(w\) with \(|n|_w = 1\).
The proof of Theorem II.2.5 treats the archimedean factors separately using Theorem I.6.5
(p. 123). The present proposition states the local conclusions at every finite completion
\(K_v\). When \(n \geq 3\), a number field containing a primitive \(n\)-th root of unity has
no real place, so the total complexity hypothesis is automatic.

Remark 3 after the corollary (p. 127) records that a purely local proof of part (a) of the
corollary is possible, and that the authors found none for part (b).
