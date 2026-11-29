# Tensor-centre action on coefficient families

Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, VI.10.7 Variant (printed p. 217 / PDF p. 223), uses
admissibility over \(B \otimes_{\mathbb C} \mathcal Z(G)\). The source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

For any smooth \(B\)-linear representation, restrict its coefficients to
\(\mathbb C\) on the same carrier. The categorical centre acts on this
complex representation by evaluating natural endomorphisms of the
identity. `Langlands.Jacquet.coefficientIntertwiner` supplies
multiplication by each \(b \in B\) as a complex intertwiner.
Naturality along these intertwiners gives \(B\)-linearity.
The evaluated endomorphisms commute with the group action, so
they restrict to the actual fixed-vector submodule for each subgroup.

`fixedVectorsTensorCenterAction` extends the centre action to the tensor
product by the algebra base-change universal property. A pure tensor
\(b \otimes z\) acts by \(b\,z(v)\). The tensor-product span of a subset
restricts to the \(B\)-span of its centre orbits. Indeed, that span is
stable under the centre by multiplication in the centre, and hence under
the tensor product by induction on sums of pure tensors. The reverse
inclusion uses the scalars \(1 \otimes z\).

`fixedVectorsTensorCenter_finite_iff` identifies finite generation for the
tensor-centre module with the span condition on actual vectors of the
representation used in `RenardFamilyFiniteTypeStatements`. The
construction applies to every commutative complex coefficient algebra
and every subgroup. For the book's admissibility condition, use the
equivalence at each compact open subgroup.
