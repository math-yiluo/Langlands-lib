# Local constancy and the smooth part of central L²

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, II.1.2, IV.2.2 and IV.3.1 (printed pp. 30, 97, 99,
PDF pp. 36, 103, 105). The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## Two readings of the definition

II.1.2 defines `C∞` by local constancy. On that reading the functions of
IV.3.1 are the elements of [CentralLocallyConstantL2](CentralLocallyConstantL2.md).
They satisfy `f(gz) = χ(z) f(g)` and their norms descend to square-integrable
functions on `G/Z(G)`. IV.2.2 requires smoothness in the definition of a
unitary representation. The right action `r(g)f(x) = f(xg)` is smooth on the
smaller model [CentralL2](CentralL2.md), where each function has a uniform
open right stabilizer. Write `i` for `centralL2ToLocallyConstant`, the
published inclusion of this model in the literal one.

## Comparison and correction

`Langlands.Renard.CompactRepresentation.CentralL2ComparisonStatement` is a
derived comparison motivated by the Remark in IV.3.1. It uses precisely the
group, character and measure hypotheses of
[CentralL2SmoothVectorsStatement](CentralL2SmoothVectorsStatement.md).
The group is Hausdorff, locally compact and totally disconnected in any
universe. The character is a homomorphism on the full centre with values
of norm one in the complex units. As in that statement, the measure
hypothesis is a right-invariant Borel Haar measure on the central quotient.
Renard assumes unimodularity of the ambient group to obtain such a measure.

`IsCentralL2Realization` specifies an injective complex-linear intertwiner
`T` from the literal space into the Hilbert completion for `centralL2Form`.
It has dense range, its squared norm on `f` is the integral of the squared
descended norm, and `T ∘ i` agrees with `toHilbert`. These conditions make
that Hilbert space a completion of the literal space as well.

The statement asks for such a `T` with the following comparisons.

* Two images coincide exactly when the descended norm of the difference
  vanishes almost everywhere. This formulation works for nontrivial `χ`,
  since the complex functions themselves need not descend.
* A literal function belongs to the image of `i` exactly when some open
  subgroup `K` satisfies `f(xk) = f(x)` for every `k ∈ K` and every `x`.
* `T f` is smooth exactly when `f` belongs to that image. In the whole
  completion, smooth vectors are exactly the `T f` with this uniform
  invariance. This is the corrected form of the Remark.

The comparison extends the published smooth-vector criterion by asking for
norm approximation of all literal functions in the same completion. It does
not assert that every locally constant function has a uniform stabilizer.
