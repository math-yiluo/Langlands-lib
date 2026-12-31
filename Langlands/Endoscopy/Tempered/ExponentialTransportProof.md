# Proof of the matrix transporter criterion

`Langlands.Endoscopy.Tempered.exponentialTransport` proves
[`ExponentialTransportStatement`](ExponentialTransportStatement.md).
The key step is to recover a matrix from its exponential whenever the
exponential is a unit. This allows conjugation by every group element,
even one that moves a point out of the chart.

## Injectivity at unit values

Let \(F\) be a proper nontrivially normed ultrametric field of
characteristic zero. Work in a complete ultrametric normed \(F\)-algebra.
For a subsingleton algebra injectivity is immediate, which covers matrices
on the empty index set.

* `series` applies `NormedSpace.exp_eq_tsum` and the zero value convention
  for a nonsummable family. A nonzero exponential forces summability of
  \(z^n/n!\).
* `product` uses `Summable.mul_of_nonarchimedean` to sum the product
  family over pairs of natural numbers. Grouping by \(i+j=n\) and
  expanding \((z+w)^n\) for commuting arguments gives the exponential
  addition law. The coefficient calculation uses
  \(\binom{i+j}{i}/(i+j)!=1/(i!j!)\).
* In `power`, induction gives \(\exp(nz)=\exp(z)^n\) whenever
  \(\exp(z)\) is a unit. The induction hypothesis makes the value at
  \(nz\) a unit too, so the product calculation applies at every step.
* `small_integer` takes a convergent subsequence of the natural numbers
  inside the compact closed unit ball of \(F\). Two successive terms far
  enough along it differ by a positive integer \(p\) of norm less than
  one.
* `ExponentialTransport.injective` applies the power identity to two
  arguments with equal unit exponentials, using \(n=p^k\). Both scaled
  arguments eventually belong to the source of
  [`HarmonicAnalysis.UnitConjugation.exponentialChart`](../../HarmonicAnalysis/UnitConjugation/ExponentialChart.md),
  on which \(z\mapsto\exp(z)-1\) is injective. Characteristic zero
  ensures that \(p^k\) is nonzero in \(F\), so cancelling this scalar
  proves equality of the original arguments.

## Transporters on the full source

Use the maximum entry norm for matrices, with submultiplicativity from
[`UltrametricMatrix.norm_mul_le`](../../Analysis/UltrametricMatrixPower.md).
Completeness follows from completeness of \(F\) and the finite product
description of the matrix space. This gives the matrix injectivity assertion.

For \(v,w\) in the source of \(e\) and \(j\in G\), let
\(C(z)=\rho(j^{-1})z\rho(j)\). This algebra automorphism commutes with
the exponential by `map_exp_sub_one`. Injectivity of \(\rho\) and the
chart formula at \(v,w\) give
\[
 j^{-1}e(v)j=e(w)
 \quad\Longleftrightarrow\quad
 \exp(C(i(v)))=\exp(i(w)).
\]
The right-hand value is \(\rho(e(w))\), a unit. Thus equality of
the exponentials implies \(C(i(v))=i(w)\) by injectivity at unit
values. Applying the exponential gives the converse. By equivariance
and injectivity of \(i\), the matrix equality is equivalent to
\(j^{-1}\cdot v=w\). This proves
[`Generic.ConjugacyChart e`](../Generic/OrdinaryRows.md) without
evaluating the chart formula at \(j^{-1}\cdot v\).
