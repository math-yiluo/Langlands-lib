# Conditional heights on cosets of a compact open subgroup

The height and action in [FacetHeightLaw](FacetHeightLaw.md) are computed
using the same element of a full fixer. Two changes of the averaging group
are useful here. One can first condition on a finite action and then forget
part of that action if the omitted values have lifts in the special compact.
This module gives the measure arguments for these operations in one field.

## Conditioning

Write \(K\) for the compact at the position, \(V\le K\) for an open
subgroup, and \(x_j\) for a complete list of representatives of \(K/V\).
Suppose \(\rho\) is a locally constant homomorphism on \(K\), trivial
on \(V\). For a parabolic \(Q\), a translation \(n\), a common height
vector \(H\) evaluated on the Levi characters, and an action value \(\sigma\),
`Inherited.Parabolic.jointHeightMass_cosets` proves

\[
 \Pr_{g\in K}[H_Q(ng)=\mathrm{ev}_L(H),\ \rho(g)=\sigma]
 =\frac{1}{[K:V]}\sum_{j\, :\,\rho(x_j)=\sigma}
 \Pr_{b\in V}[H_Q(n x_j b)=\mathrm{ev}_L(H)].
\]

The hypotheses on the list are existence and uniqueness of \(j\) such
that \(x_j^{-1}g\in V\) for every \(g\in K\). `CosetAverage.transversal`
gives this property for representatives of values of a homomorphism
with kernel \(V\). One may use a homomorphism recording more information
than \(\rho\), such as all the inner grades along with a single outer action.

`CosetAverage.cosets` partitions an open subset of \(K\) by intersection
with the left cosets, applies finite additivity and translates each part
back to \(V\). `CosetAverage.joint` applies this twice, to the joint event
and to \(K\). The action condition on a coset is constant by the kernel
hypothesis. The specialization to heights uses their local constancy and
associativity of multiplication.

## Refining the subgroup

For a homomorphism \(\rho\) on \(V\), `CosetAverage.Lifts ρ B` says that
for each element of \(V\) there is an element of \(V\cap B\) inducing the
same action value. Suppose \(V\) is compact open, \(\rho\) locally constant,
and \(B\) the integral points of the base model. Then
`Inherited.Parabolic.heightMass_kernel` proves

\[
 \Pr_{b\in\ker\rho}[H_Q(nb)=\mathrm{ev}_L(H)]
 =\Pr_{b\in V}[H_Q(nb)=\mathrm{ev}_L(H)]
\]

for every translation \(n\). The kernel is mapped into the ambient
group by the subgroup inclusion. `CosetAverage.uniform` translates the
identity fibre on the right by a chosen lift of each value. Right
invariance of the event and of Haar measure gives equal measure to all
the fibres within the event. The image is finite by compactness and
local constancy. `CosetAverage.kernel_probability` applies the calculation
also to the entire subgroup, so the image cardinality cancels. For heights,
`RationalLie.haar_right` supplies right invariance for the connected
reductive group and `LocalParabolic.height_mul_of_mem_integralPoints`
supplies invariance of the event.

The lift condition isolates the part of the averaging argument in
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, proof of Proposition 4.5, p. 1780, between (1) and
the first change of averaging subgroup. The inclusion there in a product
of the positive subgroup and the special compact provides lifts of coset
values. Here both averages are normalized, and the kernel may be that of
any locally constant action. The calculation assumes the lifts and does
not assert a geometric existence theorem or a comparison between fields.
The source is `waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
