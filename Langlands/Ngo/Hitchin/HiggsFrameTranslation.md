# Twisting restricted Higgs pairs on relative frames

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
the global Picard groupoid translates the pairs obtained by gluing.
To calculate this operation on the complement of the discs, this module
specializes the comparison of relative frames to that very twist.

Fix a parameter $a$, an invariant map $\chi$, an evaluation of the group
$J$ in the stabilizers of fields, a reference pair $P$ and a map $i$ to
the family of curves. `HiggsFiber.restrictFixed` restricts the bundle
and its field with values in the prescribed fibre. `RegularOver` says
that on every test over the source of $i$, any two points of the
restricted reference bundle with equal fields differ by a unique
$J_a$-element acting by `restrictedAction`. Pullback preserves commutation
with the structure group and preservation of the field. Together with
this hypothesis these give `regularAction`.

For affine structure group and affine $J$ and any $J_a$-torsor $R$,
`HiggsFiber.naturalTranslation` supplies representatives of the restricted
twist, natural in the Higgs pair $Q$. The representative of $(r,q)$ is
obtained by pulling back the global quotient morphism. Field preservation
follows by cancelling the inclusion of the prescribed fibre. To verify
the diagonal relation, evaluation at two bundle points with the same
field agrees by naturality. Simple transitivity of the structure group
on $P$ then identifies the element translating the first point with the
element required for the second. The global quotient relation applies,
and naturality follows from the global formula for the map on twist
representatives. This calculation assumes regularity only for $P$ after
restriction. It does not prove that all pairs locally have common fields.
