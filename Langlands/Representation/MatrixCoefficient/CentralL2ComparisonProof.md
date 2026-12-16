# The locally constant central L² space in the smooth model’s completion

`Langlands.Renard.CompactRepresentation.centralL2Comparison` proves
[CentralL2ComparisonStatement](CentralL2ComparisonStatement.md) in arbitrary
group universe. It compares the two readings of IV.3.1, printed p. 99
(PDF p. 105), in David Renard, *Représentations des groupes réductifs p-adiques*,
9 July 2026, `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
The distinction comes from II.1.2 and IV.2.2, printed pp. 30 and 97
(PDF pp. 36 and 103). The approximation and comparison below are derived
arguments for the Library’s models.

## The integral norm

Write `Q = G/Z(G)`, `A = CentralLocallyConstantL2 χ hχ μ` and
`N f` for the descended norm. In the namespace `CentralL2Comparison`,
`ae_eq_iff` uses continuity and positivity of Haar measure on nonempty
open sets to turn almost-everywhere vanishing of `N (f - h)` into pointwise
vanishing. Evaluation on representatives then gives `f = h`.

`pairing` descends `conj(f(x)) h(x)` by unitary covariance. The product
is locally constant on `Q` and integrable by the product bound for two
`L²` functions. The integral defines `form`, an invariant positive form on
`A`. Conjugate symmetry and conjugate linearity in the first variable hold
pointwise. Right invariance follows by the change of variables on `Q`.
The diagonal is the integral of `(N f)²`, so definiteness follows from
`ae_eq_iff`. `norm_formula` computes the resulting norm on the form’s
`NormedCarrier`.

## Approximation without countability assumptions on the group

`local_invariance` covers a compact open `C ⊆ Q` by images of cosets `xL`
with `L` open compact and `f` constant on `xL`. Local constancy and van
Dantzig supply these cosets inside the preimage of `C`. Take a finite
subcover and intersect the subgroups. Covariance transports invariance
from each coset to its central translates. The resulting subgroup also
preserves the complement by applying the same argument to inverse elements.
Thus `cutoff` realizes the restriction to `C`, extended by zero, as an
actual element of `CentralL2`.

`countable_cover` uses the finite measure with density `(N f)²` relative
to `μ`. Take the image in `Q` of a fixed compact open subgroup of `G`.
Its cosets are disjoint compact open sets, so only countably many have
positive mass for the finite measure. Every point with `N f ≠ 0` belongs
to one of those cosets by continuity and positivity on open sets. In
`dense`, the cutoffs over finite unions of these cosets converge to `f`.
The squared error is bounded by `(N f)²` and is eventually zero at each
point. Dominated convergence applies along the finite subsets of the
countable family. This proves density for the integral norm.

## The completed action

`realization` uses `LinearMap.extendOfIsometry` to extend the published
`toHilbert` along the dense inclusion into the normed carrier of `A`.
The two norms agree by `centralL2Form_inner_self` and `norm_formula`.
For each group element, continuous operators on the two normed spaces
intertwine on a dense subset, hence everywhere. The extension is injective
and its range contains the dense image of `toHilbert`.

`image_iff` unpacks `centralL2ToLocallyConstant_range` into pointwise right
invariance under one open subgroup. The proof of `centralL2Comparison`
uses [centralL2SmoothVectors](CentralL2SmoothVectorsProof.md) to identify
every smooth vector in the completion with `toHilbert v`. Injectivity of
the extension recovers the actual function `i v`. Conversely every such
function maps to a smooth vector. The same injectivity and `ae_eq_iff`
identify equality in the completion with almost-everywhere equality.
