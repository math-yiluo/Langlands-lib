# Trace-density rescaling and centralizer signs

The volume-weighted expression for the Harris elliptic limit uses the same trace-density scale for the orbit measures and for the compact form. Its volume factor makes the expression independent of that scale. On the diagonal torus, the signature contribution to Kottwitz's centralizer sign is determined by the equal eigenvalues that occur on opposite sides of the signature.

## Trace-density rescaling

`OrbitalMeasures.scaleDensity`, `CompactFormMeasure.scaleDensity`, and `StableClassMeasures.scaleDensity` multiply the centralizer and compact-form measures by a positive scalar \(b\) and the quotient measures by \(b^{-1}\). The proof of `isCompatible_nnreal_smul_subgroup` applies the integral scaling formulas to the two measures in Weil's formula. The factors cancel, and the trace density scales by \(b\).

`weightedStableOrbitalIntegral_scaleDensity` then cancels the factor \(b\) in the compact-form volume against the factor \(b^{-1}\) in the stable orbital integral. For two packages at the same elliptic point and with the same ambient Haar measure, `weightedStableOrbitalIntegral_eq` rescales by the ratio of their density scales. The fixed-density comparisons of stable orbital values and compact-form volumes give equality of the two volume-weighted expressions.

## Diagonal signs

`centralizerSign_eq_of_pointMatrices_diagonal` applies when the point matrices are diagonal and the squared absolute values of their entries are all the multiplier. It expresses the centralizer sign as the compact-form sign times \((-1)^q\), where \(q\) counts triples \((\tau,k,l)\) with \(k<p_\tau\le l\) and equal entries in positions \(k,l\) at \(\tau\).

The proof computes the characteristic roots and multiplicities of a diagonal matrix from its entries. A negative vector in the eigenspace of an eigenvalue exists exactly when that eigenvalue occurs in a negative coordinate. There is at most one negative coordinate at each Harris place. When it occurs, the root multiplicity minus one counts the matching positive coordinates. Summation over the places gives precisely \(q\).

`centralizerSign_eq_of_isConj_torusPoint` applies the computation to a semisimple Harris representative stably conjugate to \(\gamma_0\) whose normalization is conjugate in \(G_1\) to the inverse chart of a torus point with angles \(\theta\). Restoring the common scalar preserves equality of diagonal entries. The compact-form sign is constant on the stable class, so the resulting sign is `compactFormSign D C γ₀` times \((-1)^{\texttt{noncompactCollisionCount}(\theta)}\).
