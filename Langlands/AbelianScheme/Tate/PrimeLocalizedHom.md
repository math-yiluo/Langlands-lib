# Prime-local homomorphisms on the Tate lattice

The inclusion of the integers in \(\mathbf Z_p\) extends to a map
`PrimeLocalIntegers.toPadicInt` from \(\mathbf Z_{(p)}\), since every
integer coprime to \(p\) acts by a unit. Its composite with
\(\mathbf Z_p\hookrightarrow\mathbf Q_p\) is the inclusion through
\(\mathbf Q\) by the uniqueness of the ring map from the localization.

An actual abelian-scheme homomorphism acts on integral Tate sections, and
its rational Tate action is the scalar extension of this map.
`PrimeAdic.homPToHom0_preserves_prime_image` extends preservation to
prime-local homomorphisms by tensor-product induction. For a pure tensor
the action is the integral Tate map multiplied by the image of its scalar
in \(\mathbf Z_p\).

When all positive integers are invertible on the base,
`Tate.hom_nsmul_injective` gives torsion-freeness of the integral Hom group.
This group is therefore flat over \(\mathbf Z\). Tensoring the injection
\(\mathbf Z_{(p)}\hookrightarrow\mathbf Q\) with it proves
`homPToHom0_injective` and hence `endPToEnd0_injective`.
