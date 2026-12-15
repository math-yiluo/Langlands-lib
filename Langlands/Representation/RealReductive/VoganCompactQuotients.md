# Irreducibility and finiteness of compact quotients

`compactSetoid` records isomorphism of compact pair modules as an equivalence
relation on compact types. `finite_quotients` shows that a pairwise inequivalent
family of compact types admitting nonzero intertwining maps from a common
finite-dimensional space is finite. The source only needs a collection of
linear operators indexed by the maximal compact group.

For the compact pair, every group-stable subspace is stable under the Lie
algebra. Indeed, differentiating coefficients with a functional vanishing on
the subspace gives stability in the real directions by duality. These directions
span the complexified compact Lie algebra. The same differentiation shows that
an isomorphism of group actions respects the Lie actions as well.

Consequently each nonzero intertwiner to a compact type is surjective. If the
kernel of one such map lies in that of another, a linear section of the first
defines an intertwiner between the two types. It is nonzero and hence bijective
by irreducibility. Now induct on stable subspaces of the source, counting the
indices whose maps restrict nontrivially. Given one such index, pass to the
kernel of its restriction. This is a strictly smaller stable subspace. Every
index lost in passing to it gives an equivalent type by the kernel argument,
so only the chosen index is lost. This proves finiteness and applies in
particular to quotients of duals of finite coefficient spaces.
