# The adelic Kazhdan–Patterson factor at a complex place

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity, and let \(w\) be a complex place. The extension of
\(\mathrm{GL}_r(K_w)\) given by the factor at \(w\) of
`kpNumberFieldAdelicCocycleData` uses the arithmetic Hilbert pairing with
values in \(\mu_n(K)\). Weil evaluates the Kummer character of the first
argument on the reciprocity image of the second. Skew symmetry then
identifies this convention with the inverse of the Library's arithmetic
pairing, which is the variant used by Kazhdan and Patterson and named
`WeilHilbertSymbol` in Lean. In each convention
`kpNumberFieldPlacePairing_of_isComplex` shows that this pairing is one.

Assume the supplied Steinberg kernel homomorphism at \(w\) is trivial.
In both conventions `kpComplexPlaceCoverEquiv` identifies the extension
of the factor with \(\mu_n(K)\times\mathrm{GL}_r(K_w)\). It sends the
included root of unity \(a\) to \((a,1)\) and preserves the projection
to \(\mathrm{GL}_r(K_w)\). Its inverse on \((1,g)\) is the homomorphic
section `kpComplexPlaceSplitting`. The embedding attached to \(w\)
identifies \(\mu_n(K)\) with \(\mu_n(\mathbb C)\)
(`kpComplexPlaceRootsEquiv`), and its extension to the completion gives
an isomorphism from \(\mathrm{GL}_r(K_w)\) to
\(\mathrm{GL}_r(\mathbb C)\) (`kpComplexPlaceLinearEquiv`). Composing
these isomorphisms gives `kpComplexPlaceComplexCoverEquiv` onto
`ComplexCover r n`, over the indicated maps of roots of unity and
linear groups. These are isomorphisms of abstract groups.

## The product isomorphism

Over an arbitrary field \(F\), extend the coefficient coordinate of the
supplied level homomorphism by one outside its special-linear level.
Let \(b(g)\) be the value of this cochain on the determinant embedding
of \(g\in\mathrm{GL}_r(F)\), as in `kpLevelLinearCochain`. With trivial
kernel homomorphism the Steinberg pushout cocycle is one. Level
normalization multiplies it by the coboundary of the cochain. With
trivial determinant pairing the determinant twist contributes one for
every \(c\), so the pulled-back cocycle is
\(b(g)b(h)/b(gh)\) (`kpPullbackLevelCocycle_of_trivial`).
`kpTrivialSymbolCoverEquiv` sends \((a,g)\) to \((a b(g),g)\).
The coboundary identity makes this map multiplicative and \(b(1)=1\)
makes it the identity on the coefficient subgroup. This construction
accounts for the cochain in the adelic local factor.

Kazhdan and Patterson describe the split complex case in *Metaplectic
forms*, §0.1, p. 42 (PDF p. 9), and identify the roots of unity in the
local factors with the roots of unity of the global field in §0.2,
p. 49 (PDF p. 16). In §I.6, p. 101 (PDF p. 68), they use the product
cover over \(\mathbb C\). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

André Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XIII, §5,
Proposition 6, p. 260 (PDF p. 277), gives the Hilbert symbol convention
and its skew symmetry. The Kummer character and reciprocity map are
defined in Chapter IX, §5, p. 185, and Chapter XII, §2, p. 224,
respectively. [DOI 10.1007/978-3-662-05978-4](https://doi.org/10.1007/978-3-662-05978-4)
