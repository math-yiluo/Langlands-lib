# Restriction of Cartan roots to the zero Lie algebra

For an inner-type real reductive group, let \(\mathfrak h\) be a Cartan
subalgebra and write \(\mathfrak h_0=\mathfrak h\cap{}^0\mathfrak g\).
The central split Lie algebra is in every Cartan subalgebra by
self-normalization. Thus the split Lie algebra decomposition in
`ZeroGroupLieAlgebra` restricts to \(\mathfrak h\).
The map `zeroCartanProjection` projects onto \(\mathfrak h_0\) along the
split Lie algebra. The map `zeroCartanRootRestriction` acts on linear
forms by restriction to \(\mathfrak h_0\).

Every root vanishes on the central split Lie algebra, so extension
through the projection recovers the root from its restriction. The
complexified inclusion preserves brackets, and the central complement
commutes with every vector. The proof uses a Cartan element \(Y\) with
\(\alpha(Y)\ne 0\) to express any vector in the \(\alpha\)-root space as
\(\alpha(Y)^{-1}[1\otimes Y,X]\), which lies in the image of the
complexified inclusion. This gives a bijection of roots by restriction
and extension. Since these maps are linear, the image of a finite
positive system still partitions the roots by sign and is closed under
root addition. Restriction then carries the half sum of the positive
roots to the half sum in \(\mathfrak h_0\).

The coroot vectors use the common ambient trace form, as in
`HarishChandraParameter`. The coroot vector in \(\mathfrak h\) already
lies in \({}^0\mathfrak g\) by `corootVector_mem_lieZeroGroup`.
Evaluating its defining trace identity on \(\mathfrak h_0\) and applying
uniqueness identifies it with the coroot vector of the restricted root.
The pairings agree under restriction, so the pairings with all roots
are nonzero exactly when those with the restricted roots are nonzero.
