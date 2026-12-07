# Corollary II.2.6 of Kazhdan–Patterson along isomorphisms of local fields

The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceTransportStatement`
defines the proposition `KPExceptionalWhittakerExistenceAt F r n` (the conclusion of Corollary
II.2.6 of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.2, p. 127, at one local field). It also states `KPExceptionalWhittakerExistenceTransportStatement`:
this conclusion is invariant under isomorphisms of topological fields. The module states the
invariance and does not prove it.

## The conclusion at one field

`KPExceptionalWhittakerExistenceAt F r n` takes a nonarchimedean local field `F` (a `Field` with
`ValuativeRel`, `TopologicalSpace` and `IsNonarchimedeanLocalField`), `r n : ℕ` and
`[NeZero n]`. Its body is the body of `KPExceptionalWhittakerExistenceStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`) after the
binders `F`, `r` and `n`, copied verbatim. It quantifies over

- `hζ : (primitiveRoots n F).Nonempty`, `hn : (n : F) ≠ 0` and a pairing `H` equal to
  `KTheory.hilbertNormResiduePairing hζ` or its inverse;
- the twisting parameter `c : ℤ`, the centrality proof `hc` of the kernel of
  `typeASteinbergProjection (r + 1) F` and a character `ψ` of that kernel sending each
  `typeASteinbergDefect α x y` to `H⁻¹ x y`;
- the cover `σ = steinbergKPCocycle hc ψ n hn hA H c` of \(\mathrm{GL}_{r+1}(F)\), where `hA`
  is the proof that every element of `rootsOfUnity n F` has `n`-th power `1`, and every proof
  `hσ` that its cocycle on the diagonal torus is `torusPairing H c`.

Its conclusion is `KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ`. That is, for every
exceptional representation \(V_0(\omega')\) of this cover (the image of the standard
intertwining integral for the longest Weyl element), the space of Whittaker functionals is
nonzero when `kpFreeDotOrbitImageCount (r + 1) n c` is positive and has dimension \(1\) when
that number is \(1\).

So `KPExceptionalWhittakerExistenceStatement` is, by definition, the proposition that
`KPExceptionalWhittakerExistenceAt F r n` holds for every such `F`, `r` and `n` (in universe
`u`). The two propositions are definitionally equal, so `Iff.rfl` proves the equivalence; the module
does not state it as a theorem.

## The statement

`KPExceptionalWhittakerExistenceTransportStatement` (universe parameters `u` and `v`) says: for
nonarchimedean local fields `F : Type u` and `F' : Type v` and a ring isomorphism
`e : F ≃+* F'` such that `e` and `e.symm` are continuous, and for every `r` and every positive
`n`, `KPExceptionalWhittakerExistenceAt F r n` implies `KPExceptionalWhittakerExistenceAt F' r n`.

The hypotheses ask nothing of `e` about the valuative relations of `F` and `F'`. On a
nonarchimedean local field the valuation is determined by the topology: the topologically
nilpotent elements form the maximal ideal of the valuation ring. So a homeomorphic ring
isomorphism carries the valuation ring of `F` onto that of `F'`.

## Relation to the source

Corollary II.2.6 (p. 127) invokes Theorems I.3.5 (p. 79) and II.2.5 (p. 122). When
\(|n|_F = 1\), Theorem I.3.5 gives both conclusions directly. This includes every
positive-characteristic case in the corollary, since a primitive \(n\)-th root of unity in
characteristic \(p\) implies \(p \nmid n\).

When \(|n|_F \ne 1\), the number-field argument using Theorem II.2.5 identifies \(F\) with a
finite completion \(k_v\) of a totally imaginary number field \(k\) containing the \(n\)-th
roots of unity. The proposition makes explicit the transport implicit in that argument.
It states that the conclusion, which involves the Hilbert symbol, Steinberg cover,
principal series, intertwining integrals, Haar measures, additive characters and Whittaker
functionals, passes from \(k_v\) to \(F\) along the resulting isomorphism of topological
fields.
