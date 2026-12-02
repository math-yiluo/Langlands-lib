# Hilbert Steinberg symbols on the completions of a function field

Let \(F\) be a function field over a finite field \(k\). Fix a positive integer
\(n\) and a primitive \(n\)-th root of unity in \(F\) (`[NeZero n]`,
`hζ : (primitiveRoots n F).Nonempty`). For each place
`v : AlgebraicCurve.Place k F`, write \(F_v\) for `curvePlaceCompletion v`.
The arithmetic Hilbert norm-residue symbol on \(F_v^\times\) gives a Steinberg
symbol

\[
  s_v\colon F_v^\times\times F_v^\times\longrightarrow\mu_n(F).
\]

It is bimultiplicative and has value \(1\) when the entries sum to \(1\).
On two elements of \(F^\times\) mapped to the completion it agrees with
`curvePlaceHilbertSymbol`. It is trivial on pairs of local units at every
place. Every element of \(F^\times\) is a local unit at almost all places,
and the product over all places of the symbols on two global units is \(1\).
Here almost all means outside a finite set.

## Normalization and scope

The first argument acts by the arithmetic Artin map on an \(n\)-th root of the
second. The inverse of `curvePlaceRootsOfUnityEquiv` transports the value
along the isomorphism \(\mu_n(F)\simeq\mu_n(F_v)\) induced by \(F\to F_v\).
Thus the symbol has degree \(n\) at each place and the kernel maps for the
associated adelic torus cover are identities on \(\mu_n(F)\). In
Brylinski–Deligne (10.4.1), the symbols take values in the full groups
\(\mu_v=\mu(F_v)\) and the maps to \(\mu(F)\) raise those values to
\([\mu_v:\mu(F)]\).

The primitive root forces \(n\) to be invertible in every residue field
(`curvePlaceCompletionResidueField_natCast_ne_zero`). The tame Hilbert
formula therefore applies at each place.

The module supplies the arithmetic input to the adelic cover of a split torus.
Cover topologies, comparisons of restricted products with points over the
adèle ring, and comparisons of unit-value subgroups with integral points of
a model are outside its scope.

## Definitions and proofs

The declarations are in `Langlands.KTheory`.

- `curvePlaceUnits v` is the unit group of the valuation ring of
  `discreteLocalValuation (curvePlaceCompletion v)`.
- `mem_curvePlaceUnits_iff` identifies membership with adic valuation
  `Valued.v` equal to \(1\). Membership is equivalent to the normalized
  valuation being \(1\), expressed as two inequalities. Both valuations
  induce the same order relation by `Valuation.vle_iff_le` and
  `curvePlaceCompletion_vle_iff`.
- `units_map_algebraMap_mem_curvePlaceUnits` applies
  `curvePlaceCompletion_mem_integers_iff` to a global unit and its inverse.
  If both are integral at \(v\), their images have valuations at most \(1\).
  The valuations are reciprocal, so both equal \(1\).
- `eventually_units_map_mem_curvePlaceUnits` applies `curvePlaceFinitePoles`
  to \(a\in F^\times\) and \(a^{-1}\), so the image of \(a\) is a local unit
  outside the union of their finite sets of poles.
- `curvePlaceSteinbergSymbol hζ v` is `hilbertNormResidue` on \(F_v^\times\)
  transported to `rootsOfUnity n F`. Its two multiplication laws use
  `hilbertNormResidue_mul_left` and `hilbertNormResidue_mul_right`. Its
  Steinberg relation uses `hilbertNormResidue_steinberg` from
  `Langlands.KTheory.HilbertNormResidueSteinbergProof`.
- `curvePlaceSteinbergSymbol_algebraMap` shows that on the images of two
  units of \(F\) the Steinberg symbol equals `curvePlaceHilbertSymbol`.
  Under the injective map \(F\to F_v\), both values agree with the same
  Hilbert norm-residue value by
  `algebraMap_curvePlaceRootsOfUnityEquiv_symm_apply` and
  `algebraMap_curvePlaceHilbertSymbol`.
- `curvePlaceSteinbergSymbol_units` applies `hilbertNormResidue_tame` from
  `Langlands.KTheory.HilbertNormResidueTameProof`. In the arithmetic
  convention the formula applies `tameResiduePower` to the inverse of the
  tame symbol, after identifying residue fields. The tame symbol is \(1\)
  on two local units by `tameSymbol_unitGroup_unitGroup`.
  `eventually_curvePlaceSteinbergSymbol_units` gives the cofinite version.
- `finprod_curvePlaceSteinbergSymbol` uses the comparison with
  `curvePlaceHilbertSymbol` to identify every rational factor and applies
  the product conjunct of `functionFieldHilbertProduct` from
  `Langlands.KTheory.FunctionFieldHilbertProductProof`.

## Sources

- Brylinski and Deligne, *Central extensions of reductive groups by \(K_2\)*
  (2001), §10.4, (10.4.1), printed p. 70, and §10.7, printed pp. 71–72.
  The latter uses the tame symbol to obtain integral splittings at places
  where the order of the coefficient group is prime to the residue
  characteristic. `brylinski-deligne-2001-central-extensions`,
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- Moore, *Group extensions of p-adic and adelic linear groups* (1968), §7,
  printed pp. 184 and 186, includes function fields and states the product
  law for local factors valued in the global roots of unity.
  `moore-1968-group-extensions`,
  SHA-256 `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
- Milnor, *Introduction to Algebraic K-Theory* (1971), Lemma 11.5, printed
  p. 98, gives the tame symbol. Remarks 15.9–15.10, printed pp. 151–152,
  describe the norm-residue symbol and its Steinberg relation.
  `milnor-1971-introduction-algebraic-k-theory`,
  SHA-256 `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
- Neukirch, *Algebraic Number Theory* (1999), Ch. V, §3, Proposition (3.4),
  printed pp. 335–336, gives the explicit tame Hilbert formula with arithmetic
  Frobenius. `neukirch-1999-algebraic-number-theory`,
  SHA-256 `4f4406e097cf7cc4bfcc3eb818153d8361c5b0d8f5fb9848053d68d6c6239210`.
