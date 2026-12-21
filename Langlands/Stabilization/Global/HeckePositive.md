# Vanishing of nonnegative character coefficients

`HeckePositiveStatement` is a reduction of Arthur, *The endoscopic classification of representations*, Proposition 3.5.1, pp. 152–153 and 161–163, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Lemma 4.3.6, p. 98, (4.3.26). It separates the finite leading-orbit calculation of Arthur's Lemma 3.5.2 from the test-space and summation issues. The unitary formulation keeps each embedding as a separate coordinate. See `HeckeComparison` for the underlying comparison lemma in the Memoirs numbering.

## Finite blocks

`PositiveCharacters.BlockVanishing` concerns characters $\chi_l$ on a test space $X$, with nonnegative coefficients $c_l$. For each test only finitely many $c_l\chi_l$ may be nonzero. A `Probe` is a finite linear combination of evaluations on tests. For each index $i$ in the finite block, a probe annihilates all weighted terms outside the block. Its values on the unweighted characters inside the block have the form

$$p_i(\chi_l)=\sum_{b\in T_i,\ s(b)=l}\gamma_b\prod_{q\in S} n_{b,q}.$$

Here $s(b)$ is a source index in the block, $\gamma_b>0$, and at least one term with source $i$ has all factors nonzero. Each nonzero factor requires the weight at $i$ to be at most the weight at the source at that place, with a positive real factor in case of equality. The comparison of complex numbers uses `ComplexOrder`. The weights can encode the norm of the exponent and the reversed dimension of the Levi. Multiple indices over a single localization are permitted.

The block conclusion under `LeadingOrbitSumsStatement` says that a vanishing identity on all tests forces every $c_l$ in such a block to be zero. These hypotheses encode the leading rows of (3.5.8) or (3.5.11). They require actual evaluations on tests with the displayed entries. The harmonic analysis inputs are the local character expansion, its triangularity and the isolation of the relevant orbits by transfer and trace Paley–Wiener theory. The statement does not assert these inputs for arbitrary families.

## Global compatible families

For a `FamilySystem` $A$, a `PositiveExpansion` has a coordinate $e(l)$ for each index and a topologically irreducible action there. `character` is the trace of the integrated operator on the locally symmetric test $X_{e(l)}$ of the compatible family $X$. Repeated representations are allowed. Unlike the supplementary identity, no member is distinguished. `Bounded` requires a common finite support of the **weighted evaluations** for each `FamilyBound` of `SupplementaryTraces`, as in (3.4.12) and (3.5.1). There is no global finite support requirement on the coefficients.

The global conclusion first gives finite support at every family and `HasSum` for the regrouping into `piece e X`, the inner sum over indices at $e$. A zero member has zero contribution. If the sum of the pieces is zero for every compatible family and `Isolates` supplies a leading block through each index, all coefficients vanish. This version applies in particular to the positive weighted discrete character sums of (3.4.14). The trace formula programme supplies their expansion and the bounds by Hecke type in that application.
