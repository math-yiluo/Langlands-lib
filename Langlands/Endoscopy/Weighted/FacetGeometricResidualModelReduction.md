# A smooth model from two reductions

`geometricResidualModel_of_parameters` reduces
`GeometricResidualModelStatement` to the integral-model comparison
`IntegralModel.GeometricReductionStatement`, the finite-field criterion
`FrobeniusSplitRankStatement`, and the existence of tame parameters on
nonempty inertia-stable shifted fibres under the indicated chart
hypotheses. This internal argument compares the two reductions on
abstract groups of points.

Choose an origin model \(O\) and a torus point shifting the position
to the origin. Conjugating generic sections back by this point gives
the map `ResidualModel.shifted`, sending \(x\) to
\(h^{-1}x_{\mathrm{gen}}h\) in geometric coordinates. The subgroup
\(A\) defined by `ResidualModel.inertiaSections` consists of sections
whose shifted generic points are fixed by inertia. Corrected Galois transport acts by ordinary
Galois translation on the shifted points. Normality of inertia therefore
gives stability of their image. Choose a lift of the tame Frobenius
operator. Its action on residues is the \(q\)-th power map, where \(q\)
is the size of the residue field of the local field. The integral-model
comparison now gives one smooth model and a map \(s\) from \(A\) to the
geometric points of its special fibre.

Write \(r\) for origin reduction in split coordinates. Every point fixed
by the grading automorphism lies in \(r(A)\). Indeed, the inertia
comparison on corrected translates shows that the shifted fibre above
such a point is inertia-stable. Its stabilizer is open. To see this,
choose one geometric lift. The fibre above the identity is stable under
the full Galois group by `OriginFibre.stable`, since both the grading
automorphism and twisted Frobenius fix the identity. Products and
inverses of lifts respect reduction. Consequently the open stabilizer
of the chosen lift preserves the whole fibre. The subgroup generated
by that stabilizer and inertia is open and still preserves the fibre.
`TameParameters.exists_inertia_fixed` on this subgroup gives the
required lift.

Now take any closed split torus indexed by a finite set \(I\) in the
identity component of the descended fixed group. The descent isomorphisms
give an injective homomorphism \(j\) from the tuples of geometric units
on \(I\) into the split chart. Its image is fixed by the grading
automorphism, by compatibility of the fixed-group inclusion with
descent. Naturality of multiplicative group points gives the \(q\)-power
formula on the split torus, and the Frobenius clause of descent transports
this to twisted Frobenius on \(j\).

Restrict \(A\) to \(U=r^{-1}(\operatorname{im} j)\). The homomorphism
\(j^{-1}r\) on \(U\) is surjective. It kills the kernel of \(s|_U\)
because \(r\) maps this kernel to elements of \(p\)-power order and
iterated Frobenius on the coefficient field is injective. Hence it
factors through \(s(U)\). The kernel of the resulting quotient consists
of elements of \(p\)-power order by the other direction of the
integral-model comparison. Corrected Frobenius supplies the required
equivariance. The finite-field criterion bounds \(|I|\) by the split
rank of the special fibre. The model was chosen independently of the
torus, so taking the supremum proves the conditional rank inequality.
