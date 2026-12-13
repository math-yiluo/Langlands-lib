# Adjacent normalized holomorphy for real standard models

`RealStandardAdjacentHolomorphy` is the closed-cone holomorphy assertion for an adjacent exchange of canonical real discrete-series blocks in an arbitrary block shape. The parameters use the positive weight convention for the size-two discrete series. The normalization is that of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.1. [Original article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=3)

## From a two-block value to an ambient value

`AdjacentIntegral.exists_normalizedValue_with_pairSlice` assumes `UnnormalizedPresentationExistenceFor ℝ`. Fix a real unit \(a\), adjacent indices \(j=i+1\), and real blocks \(x_l\) of the prescribed ranks. Their singleton standard models must be irreducible admissible with block parameters \([x_l]\). Write \(q(t)=(t_i,t_j)\). Given a normalized pair value \(A_2\) at \(q(s)\), the lemma constructs a normalized ambient value \(A\) at \(s\). For every compact-finite input \(f\) and compact point \(k\), it gives
\[
  (Af)(k)=\bigl(A_2(\operatorname{pairSlice}_{s,k} f)\bigr)(1).
\]
This step imposes no half-plane condition on \(s\).

Let \(U,V\) be the ambient and pair unnormalized presentations for the same self-dual measure, with convergence bounds \(c,c_2\). Take \(V\) and the two exchanged parameter lists from the normalized pair presentation \(P\) representing \(A_2\). Keep the singleton lists elsewhere. The unique inversion makes the ambient normalizing numerator \(n_1\) and denominator \(n_2\) the pullbacks of the pair factors. Put \(D=P.\mathrm{den}\circ q\). The comparison takes place on
\[
 C=\{t:\operatorname{Re}(t_i-t_j)>\max(c,c_2),\quad n_1(t)\ne 0\}.
\]
The strict half-space is open and nonempty. Real pair \(L\)-factor regularity gives a point where the entire \(n_1\) is nonzero, so its nonzero locus is open and dense. Thus \(C\) is open and nonempty.

On \(C\) the two unnormalized denominators are nonzero and the slice identifies the integrals. The normalization identity for \(P\) shows that the multiplier
\[
 b=\frac{D\,n_2}{n_1\,U.\mathrm{den}}
\]
turns the ambient chart numerator at a compact point into the pair chart numerator on the slice at the identity. For a general target Levi element and compact point, triangular decomposition and principal-series covariance supply two entire factors, the inverse inducing character and the diagonal character. This gives an entire extension of each multiplied chart coefficient.

The module `CompactChartContinuation` supplies `exists_normalizedPresentation_of_compactChartContinuation`. The permuted blocks are admissible, the real pair epsilon factors are entire, and \(D\) is entire with \(D(s)\ne 0\). With the coefficient extensions and \((n_1 U.\mathrm{den})b=D n_2\) on \(C\), the theorem gives a normalized presentation with denominator \(D\) and the stated chart identities everywhere. At \(k\) the Levi and triangular factors can be taken to be identities. Changing exponents preserves compact restrictions and commutes with slicing, so division by the common denominator at \(s\) gives the displayed formula.

`AdjacentIntegral.normalizedHolomorphicAt_of_pair` takes the value of a regular pair presentation and retains the resulting regular ambient presentation.

`realStandardAdjacentHolomorphy` assumes unnormalized presentation existence. It applies the rank-one result, the two mixed-size formulas, or the two size-two formula according to the exchanged blocks. The unitary discrete parameters have zero real exponents, so the pair half-plane in those results is exactly the half-plane of the exchanged spectral parameters.
