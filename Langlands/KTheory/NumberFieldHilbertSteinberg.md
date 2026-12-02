# The Hilbert symbols of a number field as Steinberg symbols on its completions

Let \(K\) be a number field containing a primitive \(n\)-th root of unity, for
a positive integer \(n\) (`[NeZero n]`, `hζ : (primitiveRoots n K).Nonempty`).
The module `Langlands.KTheory.NumberFieldHilbertSymbol` defines the local
Hilbert symbols of degree \(n\) of two elements of \(K^\times\) at the places
of \(K\), with values in the one group \(\mu_n(K)=\) `rootsOfUnity n K`. This
module extends them to a Steinberg symbol at each completion \(K_v\)

\[
  (\ ,\ )_v\colon K_v^\times\times K_v^\times\longrightarrow\mu_n(K)
\]

in the sense of `SteinbergSymbol` of `Langlands.KTheory.MilnorK2` (bimultiplicative
and trivial on pairs \((a,b)\) with \(a+b=1\)). Its restriction to the image of
\(K^\times\) gives the symbol of `NumberFieldHilbertSymbol`. The following
properties supply the arithmetic inputs for the adelic cover in
`Langlands.Covering.BrylinskiDeligne.TorusK2AdelicCover`.

* almost all \((\ ,\ )_v\) are trivial on pairs of local units;
* every element of \(K^\times\) is a local unit at almost all places;
* Hilbert reciprocity gives \(\prod_v(a,b)_v=1\) for \(a,b\in K^\times\),
  with the product taken over all places.

## Sources and normalization

* In *Central extensions of reductive groups by \(K_2\)*, Publ. Math. IHÉS 94
  (2001), Brylinski and Deligne state reciprocity for a global field \(F\) in
  §10.4, equation (10.4.1) (printed p. 70). Their map to the group \(\mu\) of
  roots of unity of \(F\) takes the product of the
  \(\zeta_v^{[\mu_v:\mu]}\) over noncomplex places, where \(\mu_v\) is the
  full group of roots of unity of \(F_v\). A complex place contributes \(1\).
  In §10.7 (printed pp. 71–72), the tame symbol gives triviality on local
  units at finite places where \(|\mu_v|\) is prime to the residue
  characteristic. Literature ID `brylinski-deligne-2001-central-extensions`.
* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ.
  Math. IHÉS 35 (1968), §7 (printed p. 186), gives the reciprocity formula
  from idèle reciprocity in the paragraph preceding Theorem 7.2. Theorem 7.2
  records the trivial complex factor. The real and complex symbols are
  described in §3 (printed pp. 169–172). Literature ID
  `moore-1968-group-extensions`.
* John Milnor, *Introduction to Algebraic K-Theory* (1971), Remarks
  15.9–15.10 (printed pp. 151–152), describes the local symbol of degree \(n\)
  using arithmetic reciprocity and the Kummer pairing, including the
  Steinberg relation. Literature ID `milnor-1971-introduction-algebraic-k-theory`.

The Lean family fixes one degree \(n\) at every place. The inverse of
`rootsOfUnityEquivOfRingHom` transports the finite-place symbol along the
isomorphism \(\mu_n(K)\simeq\mu_n(K_v)\) induced by \(K\to K_v\). At a real
place the equivalent transport uses the real embedding of \(K\). The complex
symbol is already the constant \(1\) in \(\mu_n(K)\). The global formula then
takes the ordinary product in \(\mu_n(K)\).

## Finite places

A finite place is a maximal ideal `v : HeightOneSpectrum (𝓞 K)` of the ring of
integers, and \(K_v\) is the completion
`(NumberField.HeightOneSpectrum.adicAbv K v).Completion` of \(K\) for the
\(v\)-adic absolute value, with the valuation relation and the structure of
nonarchimedean local field that `NumberFieldHilbertSymbol` uses
(`finitePlaceLocalArtinCompletionValuativeRel`,
`finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField`, local instances
here).

* `finitePlaceCompletion_vle_iff` identifies \(x\le_v y\) with
  \(\lVert x\rVert\le\lVert y\rVert\).
* `norm_algebraMap_finitePlaceCompletion` identifies the norm of the image of
  \(a\in K\) in \(K_v\) with the \(v\)-adic absolute value of \(a\).
* `finitePlaceUnits v` is the unit group of the valuation ring of
  `discreteLocalValuation` on \(K_v\). By `mem_finitePlaceUnits_iff`, a unit of
  \(K_v\) lies in it exactly when its norm is \(1\).
  `units_map_algebraMap_mem_finitePlaceUnits` applies this criterion to the image
  of \(a\in K^\times\) with \(|a|_v=1\).
* By `eventually_adicAbv_eq_one`, a nonzero element of \(K\) has
  \(v\)-adic absolute value \(1\) for almost all finite places \(v\).
* `natCast_residue_finitePlaceCompletion_ne_zero` says that if \(|n|_v=1\),
  then \(n\) is nonzero in the residue field of \(K_v\).
* `finitePlaceSteinbergSymbol v hζ` is the Steinberg symbol
  sending \((a,b)\) to the element of \(\mu_n(K)\) with image the arithmetic Hilbert
  norm-residue symbol `hilbertNormResidue` of \(a,b\in K_v^\times\). It is
  bimultiplicative by `hilbertNormResidue_mul_left` and
  `hilbertNormResidue_mul_right`, and the Steinberg relation is the theorem
  `hilbertNormResidue_steinberg` of
  `Langlands.KTheory.HilbertNormResidueSteinbergProof`.
* By `finitePlaceSteinbergSymbol_algebraMap`, the value on the images of
  \(a,b\in K^\times\) is definitionally `finiteHilbertSymbol hζ v a b`.
* `finitePlaceSteinbergSymbol_units` proves triviality on pairs of local units
  when \(|n|_v=1\).

## Infinite places

For an infinite place `w : InfinitePlace K`, \(K_w\) is Mathlib's
`w.Completion`.

* `realPlaceSteinbergSymbol hζ hw`, at a real place, is the real Hilbert symbol
  of the images under the isomorphism \(K_w\to\mathbb R\) extending the real
  embedding (`InfinitePlace.Completion.extensionEmbeddingOfIsReal`), carried
  back to \(\mu_n(K)\) along the real embedding of \(K\). Here \(n\) is \(1\) or
  \(2\) because \(\mathbb R\) contains a primitive \(n\)-th root of unity
  (`eq_one_or_eq_two_of_isReal`). For \(n=2\), the symbol is \(-1\) exactly on
  pairs of negative numbers. By `realPlaceSteinbergSymbol_algebraMap`, the value
  on the images of \(a,b\in K^\times\) is `realPlaceHilbertSymbol hζ hw a b`.
* `infinitePlaceSteinbergSymbol hζ w` is the real-place symbol at a real place
  and the trivial symbol at a complex place.
  By `infinitePlaceSteinbergSymbol_algebraMap`, the value on the images of
  \(a,b\in K^\times\) is `infiniteHilbertSymbol hζ w a b`.

## All places

* `NumberFieldPlace K` is the type of places of \(K\), the disjoint union
  `HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K` of the finite and the infinite
  places.
* `placeCompletion K v` is the completion \(K_v\) at a place, with its field
  structure `placeCompletionField` and its \(K\)-algebra structure
  `placeCompletionAlgebra`.
* `placeUnits K v` is the subgroup of local units of \(K_v^\times\), given by
  `finitePlaceUnits v` at a finite place, the whole group \(K_v^\times\) at an
  infinite place.
* `placeSteinbergSymbol hζ v` is the Steinberg symbol on \(K_v\) with values in
  \(\mu_n(K)\), given by `finitePlaceSteinbergSymbol` at a finite place and
  `infinitePlaceSteinbergSymbol` at an infinite place.
* `eventually_placeSteinbergSymbol_units` shows that for almost all places \(v\)
  the symbol `placeSteinbergSymbol hζ v` is trivial on pairs of elements of
  `placeUnits K v`.
* By `eventually_units_map_mem_placeUnits`, for \(a\in K^\times\) the image of
  \(a\) in \(K_v^\times\) lies in `placeUnits K v` for almost all \(v\).
* `finprod_placeSteinbergSymbol` proves that for \(a,b\in K^\times\) the product
  over all places \(v\) of `placeSteinbergSymbol hζ v` on the images of \(a\)
  and \(b\) in \(K_v^\times\) is \(1\). The product is a `finprod` over
  `NumberFieldPlace K`, and the proof shows that its support is finite.

All units are local units at an infinite place, so the restricted products
formed using `placeUnits` allow arbitrary components there. The finite set of
infinite places may be included in the exceptional set for tame triviality.

## Proofs

For `mem_finitePlaceUnits_iff`, membership in the unit group of the valuation ring
means \(v(a)=1\) for the normalized valuation, that is \(a\le_v1\) and
\(1\le_va\), and by `finitePlaceCompletion_vle_iff` this is
\(\lVert a\rVert\le1\) and \(1\le\lVert a\rVert\).

`eventually_adicAbv_eq_one` uses Mathlib's `FinitePlace.hasFiniteMulSupport`,
which says that a nonzero element has absolute value \(1\) at almost all
elements of `FinitePlace K`. The equivalence `FinitePlace.equivHeightOneSpectrum`
carries the statement to the maximal ideals.

For `natCast_residue_finitePlaceCompletion_ne_zero`, the image of \(n\) in
\(K_v\) has norm \(|n|_v=1\) and hence multiplicative valuation \(1\). Thus
\(n\) is a unit of the ring of integers of \(K_v\), and its image in the residue
field is a unit.

For `finitePlaceSteinbergSymbol_units`, use the tame formula
`hilbertNormResidue_tame` of `Langlands.KTheory.HilbertNormResidueTameProof`,
valid because \(n\) is invertible in the residue field. It computes the
Hilbert symbol of \(a,b\) by applying `tameResiduePower` to the inverse of the
tame symbol transported to the residue field of \(K_v\).
`tameSymbol_unitGroup_unitGroup` gives tame symbol \(1\) for two units of the
valuation ring, and the transport to \(\mu_n(K)\) sends \(1\) to \(1\).

For `realPlaceSteinbergSymbol`, the ring homomorphism
\(K_w\to\mathbb R\) preserves the relation \(a+b=1\). The real clause of
`archimedeanHilbertSymbol_laws` gives value \(1\) on this pair, and transport
to \(\mu_n(K)\) preserves \(1\).
`realPlaceSteinbergSymbol_algebraMap` uses that the isomorphism extends the
real embedding of \(K\)
(`InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe`).

For `eventually_placeSteinbergSymbol_units`, \(n\ne0\) in \(K\), so \(|n|_v=1\)
for almost all finite \(v\) by `eventually_adicAbv_eq_one`. At these places the
symbol is trivial on units by `finitePlaceSteinbergSymbol_units`. The
exceptional set is contained in the union of a finite set of finite places and
the finite set of infinite places.
`eventually_units_map_mem_placeUnits` applies `eventually_adicAbv_eq_one` to
\(a\) and uses `units_map_algebraMap_mem_finitePlaceUnits`. At an infinite place
the image lies in the full unit group.

For `finprod_placeSteinbergSymbol`, by `finitePlaceSteinbergSymbol_algebraMap` and
`infinitePlaceSteinbergSymbol_algebraMap` the factor at \(v\) is the finite or
infinite Hilbert symbol of \(a,b\) of
`NumberFieldHilbertSymbol`. The theorem `numberFieldHilbertProduct` of
`Langlands.KTheory.NumberFieldHilbertProductProof` says that almost all
finite-place symbols are \(1\) and that the product of the infinite-place
symbols times the product of the finite-place symbols is \(1\). The support of
the family over `NumberFieldPlace K` is contained in the disjoint union of the
finite support at the finite places and the finite set of all infinite places,
and the product over this disjoint union is the product of the two partial
products (`Finset.prod_disjSum`).
