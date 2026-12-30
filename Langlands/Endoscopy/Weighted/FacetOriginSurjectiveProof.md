# Surjectivity of reduction on the full fixer

`originSurjective` proves `OriginSurjectiveStatement` from `FacetOriginReduction`.
It applies `originSurjective_of_parameters` from `FacetOriginDescent` to
`OriginFibre.tameParametersStatement` from `FacetOriginParametersProof`.

Fix \(z\) in `Γ.FixedPoints` and put \(H=C.point\,h\). The fibre consists of
the geometric points \(x\) for which \(HxH^{-1}\) is the generic point of
an integral section reducing to \(z\). Surjectivity of section reduction
gives a point of this fibre after undoing the conjugation.
`OriginFibre.stable` uses the two fixed-point conditions on \(z\) to show
that inertia and a lift of Frobenius preserve the fibre. Products of
nonnegative powers of this lift with inertia form a dense set. The stabilizer
of each geometric point is open, so each Galois element acts on that point
like one of these products.

We can now apply `OriginFibre.tameParametersStatement` to the fibre.
The geometric construction uses characters and the adjoint action to
detect tangent directions, then uses Henselian parameters to identify the
fibre with an open unit polydisc. The coordinates are defined over a
finite tame extension.

In these coordinates `OriginFibre.TameParameters.exists_fixed`
minimizes the largest coordinate displacement by representatives of the
finite quotient by the parameter level. It minimizes over the compact set
of tuples fixed by that level. If the minimum were positive, a weighted
average of the orbit in coordinates would give another level-fixed point.
The weights sum to one, and Galois acts on them by the same permutation
as on the orbit indices. Thus the first-order terms cancel, and the
strict error bound in `TameParameters.linear` puts every new displacement
below the previous maximum.
Thus the minimum is zero, and injectivity of the coordinates gives a point
fixed by the whole Galois group.

Finally `OriginFibre.exists_fixer_of_fixed` descends this point to the base
field. The section witnessing fibre membership gives shifted integrality,
which implies membership in the fixer by `integral_le_fixer`. The given
inclusion `hle` defines reduction on that fixer. Injectivity of the generic
point map identifies the section used by `M.fixerReduction` with the
witnessing section, so its reduction is \(z\).
