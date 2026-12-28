# Nonvanishing of the symmetric Hecke action

In Arthur, *The Endoscopic Classification of Representations*, §3.5,
p. 161, the argument before (3.5.9) restricts to the spectrum unramified
outside a finite set of places. `HeckeNonzeroStatement` is an auxiliary
criterion for obtaining local components in this argument.

Let $G$ be affine over a number field $F$ and $D$ a global Hecke datum
with trivial central subgroup. Fix the local symmetries and assume
`ProductAt` for some finite set of places. This includes a symmetric test
restricting to the prescribed outside unit, with value one at the identity.
The condition `SeparatesIdentity` asks that for each $x\ne 1$ some
continuous real function $u$ with $u(x)\ne u(1)$ preserve the symmetric
test space by pointwise multiplication. The choice of $u$ may depend on
$x$ and the test space need not separate two points related by a symmetry.

For any `TestAction` on a nonzero Hilbert space with these tests, some
integrated test operator is nonzero. The measure is the Haar measure
specified by the action, with no volume normalization required. Neither
unitarity nor irreducibility is assumed. The criterion leaves the
separation condition on the Hecke datum explicit.
