# Composition of twisted splitting paths

`SplittingCompositionStatement` gives the semilinear product law for the Weyl labels of three compatible paths. If the Tits section intertwines the pinned Galois action, the corresponding torus values obey the same product law with the natural Galois action on the torus.

## Data and identities

Let $K$ be a separable closure of $F$. Use [splitting frames](SplittingPath.md) $X,Y,Z$ for the same twisted pinning, torus embedding, twist and invariant $a$-data. Take any paths $P:X\to Y$, $Q:Y\to Z$, $R:X\to Z$ with Galois elements $\sigma,\tau,\sigma\tau$ respectively. For $\delta$ the action of $\sigma$ on the pinned root datum, the Weyl labels satisfy
$$
w_R=w_P(\delta w_Q\delta^{-1}).
$$
`TwistedPinning.GaloisEquivariant` requires for each $\sigma,w$ a Weyl element $v$ with underlying automorphism $\delta w\delta^{-1}$ and $\sigma(n(w))=n(v)$ on points. This is the equivariance conclusion in `TransferFactor.TitsWordComparisonStatement` for the given section. Under this hypothesis,
$$
R.\mathrm{value}=P.\mathrm{value}\,\sigma(Q.\mathrm{value}).
$$
The three normalizer decompositions are inputs. The conclusions hold without requiring the decomposition for $R$ to have been constructed from the other two.

## Origin

For equal frames the law of values is the cocycle identity of the splitting invariant. Allowing distinct frames gives the identity used for change of Borel as well, by taking one Galois element equal to the identity. This is a derived formulation of the multiplication of the [corrected representatives](SplittingFormula.md) in those two arguments.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, formulas (2.1.3)–(2.1.5), Lemma 2.2.2 and Proposition 2.2.3.
