# A segment with an arbitrary center in the Jacquet calculation

In AGIKMS §§7.4–7.5 the ordinary parameter has pairs of segments with opposite centers. `JacquetBlockStatement` derives the comparison for one segment from `SegmentZetaStatement`, which is the identity for a single Frobenius eigenvalue and a single GL weight. The statement uses any real $q>1$, any multiset $Z$ of nonzero complex numbers and any GL length $n$.

Let $P(c,l)=\texttt{initialBlock }q\ Z\ n\ c\ l$. Thus $c$ is the doubled center and $l$ the Deligne length. `JacquetGamma.Block` asserts the following identities.

* The string $\prod_{j=0}^{l-1}P(2j+1-l,1)$ is `initialString` pointwise, including the empty product at $l=0$.
* For each $c$ and each $l>0$, $P(c,l)$ is nonzero on a punctured neighborhood of zero.
* On such a neighborhood, $\prod_{j=0}^{l-1}P(c+2j+1-l,1)/P(c,l)$ is `JacquetGamma.raw`, the product of `rawZetaTerm` over $z\in Z$ and the doubled weights $2i+1-n+c$ for $0\le i<n$. The neighborhood may depend on $c,l$.

## Relation with the modified gamma factors

`JacquetGamma.Family` records a tensor presentation of `StarFactors` at one rank. Its two bases are Weil representations with trivial Deligne action. The first has already been conjugated. The associated parameter of the GL block has the weights in `InitialGLShape`. The two remaining presentations use `InitialFamilyShape` for the exchanged blocks `initialStrings φ` and for an arbitrary multiset $\Delta$ of triples of Weil label, doubled center and Deligne length. A final hypothesis identifies the infinitesimal parameters before tensoring.

`Family.spectrum` is the inertia-fixed Frobenius spectrum of the tensor of the two bases at each label. Given `InitialTensorStatement`, the lemmas `Family.numerator` and `Family.denominator` identify the actual normalized factors with `initialNumerator` and `initialDenominator` respectively, each multiplied by the same underlying Weil epsilon value. This follows by applying the tensor expansion to the two presentations and `JacquetGamma.num_eq` and `den_eq` to the two epsilon factors. No construction of the presentations is asserted here.

These are derived formulations of the comparisons in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.3–7.5, especially pp. 129–132. The parametrization of the ordinary segments is as in Corollary C.5.2, pp. 177–178.
