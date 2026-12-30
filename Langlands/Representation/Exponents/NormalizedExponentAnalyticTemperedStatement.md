# Normalized Jacquet exponents and analytic temperedness

`Langlands.Aubert.General.RepresentedParabolic.NormalizedExponentAnalyticTemperedStatement`
states a criterion for a connected reductive group scheme `G` over a
characteristic zero nonarchimedean local field `F : Type`. Write \(H=G(F)\)
with `RationalPointFamily.pointTopology`. The statement makes Hausdorffness
of the field, local compactness of \(H\) and the `NonarchimedeanGroup`
instance on \(H\) explicit.

Let \(\pi\) be a smooth admissible complex representation of \(H\), of
finite length over the group algebra, admitting a positive definite invariant
Hermitian form (`IsUnitarizable`). The criterion equates the following two
conditions.

1. [`IsNormalizedExponentTempered hG π`](ArbitraryParabolicTempered.md) holds.
   Besides admissibility, this requires a compatible root presentation for
   every rational parabolic, rational Levi and split component. For every
   such presentation and every matching geometric unipotent radical giving
   a Levi decomposition, each generalized split-component exponent \(\chi\)
   of the normalized Jacquet module has `normalizedRealPart` in
   `pres.nonnegCone`. This is the cone of nonnegative linear combinations
   of the restricted simple roots. With the \(q^{-s}\) convention,
   \(|\chi(a)|=q^{-\langle s,v(a)\rangle}\), so the condition permits equality
   to one on contracting directions. It includes the full-group test.
2. Every irreducible smooth subquotient \(\tau\) satisfies
   [`IsTemperedModCenter τ.representation Measure.haar`](../Classification/Tempered.md).
   Thus \(\tau\) is admissible and has a unitary central character. For every
   vector \(v\), smooth dual functional \(\ell\) and real \(\varepsilon>0\),
   the function
   \[
       g Z(H) \longmapsto |\ell(\tau(g)v)|
   \]
   belongs to \(L^{2+\varepsilon}(H/Z(H))\). Unitarity makes this norm
   well defined on the quotient by the full group center. The quotient
   carries its Borel measurable structure and `Measure.haar`. Different
   constituents may have different central characters.

The second condition quantifies over all pairs of intertwiners
\(\pi\hookleftarrow B\twoheadrightarrow\tau\) with the indicated injectivity
and surjectivity. The carriers of \(\pi,B,\tau\) share an arbitrary universe
`u`. This is the body of `Langlands.Stabilization.Local.WeightedPadic.TemperedConstituents`
on the underlying rational group. The criterion uses only ordinary representations.

## Derivation of the formulation

This is a derived comparison of the two Library predicates. The finite-length
form comes from the irreducible case by semisimplicity. Compact open subgroups
are cofinal here, so `Langlands.admissibleUnitarySemisimplicity` applies.
In a finite direct sum the normalized Jacquet module splits over the summands,
and any nonzero generalized weight vector has a nonzero component of the same
weight. Conversely, normalized temperedness passes to subquotients by
`IsNormalizedExponentTempered.of_injective_intertwining` and
`IsNormalizedExponentTempered.of_surjective_intertwining`. Even for the zero
representation the required presentations exist by
`Langlands.GroupScheme.parabolicRootPresentationExistence`.

The analytic comparison is motivated by the power calculation in
[`CasselmanPowerCellNecessity`](CasselmanPowerCellNecessity.md). For a
contracting element with modulus \(0<\delta<1\), the normalized exponent
contributes a coefficient factor \(\delta^{1/2}|\chi(a)|\) per step against
a volume factor \(\delta^{-1}\). At power \(2+\varepsilon\) the resulting
geometric ratio is
\(\delta^{\varepsilon/2}|\chi(a)|^{2+\varepsilon}\). When \(|\chi(a)|\le 1\)
it is strictly below one for each positive \(\varepsilon\), even allowing
polynomial factors in the summation index. When \(|\chi(a)|>1\), it exceeds
one for sufficiently small positive \(\varepsilon\). This explains the weak
inequality. The [square-integrability criterion](ArbitraryParabolicCasselmanProof.md)
uses power two and a strict cone. The present module states the comparison at
all powers \(2+\varepsilon\) without assuming coefficient estimates or proving
the equivalence.
