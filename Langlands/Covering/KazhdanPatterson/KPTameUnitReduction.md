# Reduction of tame unit transfer to nonsplit scalar powers

`kpTameUnitReduction` proves `KPTameUnitReduction`. It derives
`KPUnitHeckeUnrestrictedStatement` from two local hypotheses over
characteristic-zero nonarchimedean local fields containing a primitive
$n$th root of unity with $n$ prime to the residue characteristic.

* In even degree `KPFactorStarSign` gives the sign of a regular-power
  element as a product in torsion centralizer coordinates. Each factor
  contributes one for split torsion and the local star sign otherwise.
* `KPTameNonsplitUnit` concerns $g=su$ in positive rank over $L$, with
  integral Jordan parts and $s^n=xI$ for a unit $x$ having no $n$th root
  in $L$. Assume $g^n$ and $u$ are regular semisimple. Let $\chi$ be a
  complex character trivial on units with kernel the norms from the splitting
  field of $X^n-x$. On the common centralizer quotient, the weighted unit
  orbital integral at $u$ with weight $\chi\circ\det$, multiplied by
  $\Delta(u)$ and in even degree by the star sign of $g$, equals the ordinary
  unit orbital integral at $g$ multiplied by $\Delta(g)$. The precise
  requirements on the centralizer, character and measure are those of
  `RelativeUnitComparison`.

Both comparisons are hypotheses of this reduction. The construction extends
`kpUnitHeckeComparison_of_primeFactors` and `kpIntegralFactorAssembly` to
arbitrary multiplicities and any number of nonsplit factors.

## Proof

Ranks zero and one are diagonal. In higher rank the Steinberg defect
computes the torus cocycle. The integral test function reduction and
`kpIntegralUnitIdentity_of_noncoprimeCentralizers` reduce the question to
the centralizer of the powered torsion part. In this centralizer
`kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons` supplies the
product coordinates and the Hilbert weights, with the exponent $1$ or $-1$
according to the orientation of the pairing.

Transporting the Jordan decomposition gives integral parts in each coordinate.
The residue characteristics agree by valuation compatibility. Evaluation on
vectors supported in a single factor gives the scalar-power identity there.
The scalar is a unit since it has finite order. Regularity of each powered
matrix follows from `regularSemisimple_scalarCoordinate`. A common sequence of
powers converges to the torsion scalars, so `kpTorsionCoordinateWeyl_pair`
factors both Weyl terms. The determinant correction is trivial on units by
tameness. The sign hypothesis distributes the remaining coefficient in even
degree.

If the scalar has an $n$th root, the binomial splits and the Hilbert weight is
trivial. Apply `kpSplitFactorRelativeUnit`. Otherwise the torsion polynomial
cannot split since a root would give a root of the binomial. The identity
$g^n=xu^n$ gives regularity of $u^n$ and hence of $u$. The coprime powers of
$u$ tending to one give $\Delta(g^n)=\Delta(u)$. Faithfulness sends the sign
root of $-1$ to $-1$, which is its own inverse. Finally `kpTameHilbertWeight`
identifies the character kernel and its unit restriction, giving precisely the
hypotheses of the second comparison.
