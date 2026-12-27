# Comparison outside the simultaneous parameter image

`HeckeOffImageStatement` combines the spectral and character arguments of Arthur, *The Endoscopic Classification of Representations*, §§3.4–3.5, pp. 145–163, Proposition 3.4.1, Corollaries 3.4.2–3.4.3 and Proposition 3.5.1. Compare Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 95–98, Proposition 4.3.4, Lemma 4.3.6 and Corollaries 4.3.7–4.3.8. The statement distinguishes the following steps by their hypotheses.

## Ambient comparison

The ordinary diagram uses a quasisplit designated auxiliary component along each proper link. Its target restriction extends by zero on the other components. The simple invariant and stable contributions below refer to the indicated component tests in this same diagram.

`Twisted.SpectralExpansion` fixes the forms, level sums and global classes of one twisted stabilization, their specialization to parameters and the shell expansions on every display. It includes a test chart, the occurrence data on automorphic forms, and the spectral inputs of `HeckeSpectralImage`. The constituent and display realization implications are explicit hypotheses of the statement. Ordinary models, character dictionaries, symmetric transfers and lower product and induction rules are supplied by `SimpleSites.Spectra` for the same diagram.

At each nonnegative radius, the ambient support follows by taking the display of nonzero pairs. The same class comparison gives a `FamilyIdentity` on **all** compatible families of symmetric tests. This uses `HeckeFamily` and stability of the component expansions. Neither argument invokes lower-degree support. Uniqueness of automorphic representatives at a level above a parameter class gives the single-family evaluation as a separate implication.

## The weighted trace identity

Now assume support and exhaustion in strictly smaller standard degrees. Fix \((t,c)\) outside the image of \(\psi\mapsto(t(\psi),c(\psi))\), with \(t\ge0\). `HeckeSimpleSystems` kills the nonsimple product terms and reduces the simple terms to compression traces on their original discrete spectra. For a compatible family \(Y\), the component at \(c\) of the ambient side vanishes. On the other side each weighted term equals `traced`, which extends the weighted compression trace by zero away from the simple indices. Hence
\[
  \sum_{j\ {\rm simple}}\iota_j\,
  \operatorname{tr} R_{j,t,c}(Y_j)=0.
\]
Here \(R_{j,t,c}\) uses the whole inverse image of \(c\) under transfer. `sum_traced` proves the sum law by the finite support of \(Y\) and linearity of the trace form. `OffImage` records the reduction and the identity before any appeal to positivity.

## Individual vanishing and decomposition

`Frames` supplies one adapted spectral frame per simple group with common normalization, the Cartan Casimir compatibility and the mass condition of `HeckeCasimir`. These yield counted spectra, trace class, finite multiplicities and uniform finiteness on test bounds. `LocalModels` asks, at each excluded pair, for one choice of irreducible models such that every index can be included in a regular localization. This includes transfer and stable orbital rows, tensor and bound compatibility, outside-unit detection, finite blocks and triangularity as in `HeckeProductRows` and `HeckeProductBlocks`.

The product block theorem isolates the positive expansion for that choice. The weighted character argument then empties the entire selected fibre on each simple group. `Exclusion` records this and the zero traces. The two equalities of the reduction give support on symmetric tests for both invariant and stable distributions. Injectivity of the parameter class map comes from finite block rigidity. With the ordinary partition, exhaustion now gives an equivariant orthogonal Hilbert sum and the projection series. Finally the component invariant form and the residual stable form each have the indicated fixed-radius parameter expansion on symmetric tests, with finite support uniformly on each test bound. These are conditional conclusions. The existence of the spectral frames and regular localizations is separate from this comparison.
