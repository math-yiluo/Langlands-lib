# The normalizer decomposition for a pair of splitting frames

`SplittingDecompositionStatement` gives existence and uniqueness of the splitting path between any two frames over each Galois element. Its Weyl label and its torus value are locally constant functions of that element.

## Formula

Let $K$ be a separable closure of $F$, with [splitting frames](SplittingPath.md) $X,Y$ for the same data. For every $\sigma\in\mathrm{Gal}(K/F)$ there is exactly one pair of a Weyl label $w$ and a point $t$ of the pinned torus with
$$
h_X^{-1}\sigma(h_Y)=n(w)t.
$$
Here the torus point is embedded in the group and the section $n$ is the one in the twisted pinning. The two local constancy assertions concern $w$ and the corrected path value in $T(K)$, for the Krull topology on the Galois group. They apply to any family of paths over the Galois elements.

## Origin

The splitting invariant uses the normalizer decomposition with $X=Y$. The change of Borel uses the decomposition between frames. The two cases are combined here, with a local constancy assertion to allow passage to Galois cohomology.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, formulas (2.1.3)–(2.1.5), Lemma 2.2.2 and Proposition 2.2.3.
