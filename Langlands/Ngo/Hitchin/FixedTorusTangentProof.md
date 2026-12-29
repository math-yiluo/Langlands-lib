# Proof of the fixed subgroup criterion

`fixedTorusTangent` proves `FixedTorusTangentStatement` for a finite
group \(G\) acting on a split torus via its cocharacter lattice. If the
integral coinvariants are finite, `fixedTorusCoinvariants` shows that
multiplication by \(|G|\) kills the fixed subgroup. Its inclusion into
the split torus factors through the kernel of that multiplication.
The factor is a closed immersion because the inclusion is one.
The torus is of multiplicative type, so its torsion kernel is finite
even when \(|G|\) vanishes in the field.

The infinitesimal criterion is independent of the coinvariant condition.
Write \(a_{ji}(g)\) for coordinate \(j\) of \(\rho(g)b_i\) in the given
basis. On an affine test scheme \(\operatorname{Spec}R\), `affine`
identifies points of the fixed subgroup with tuples of units satisfying
\[
   \prod_i u_i^{a_{ji}(g)}=u_j \quad\text{for all }g,j.
\]
By `affine_natural`, restriction applies the ring map coordinatewise.

If the fixed subgroup is formally unramified, a tuple of fixed units
restricting to the identity along a surjection with square-zero kernel
is the identity. Here `nilpotent` checks the ideal sheaf condition on
global sections via the affine comparison isomorphisms. For a fixed
vector \(x\) over the field, apply uniqueness to
\((1+\varepsilon x_i)_i\) in the dual numbers. These units satisfy the
monomial equations because \(a\mapsto 1+\varepsilon a\) is a group
homomorphism. Their second coordinates must vanish.

Conversely, consider two points over a \(k\)-algebra \(R\) that agree
modulo a square-zero ideal. Their coordinatewise quotient has entries
in the kernel of reduction on units. On this kernel \(u\mapsto u-1\)
turns multiplication into addition, since products of two ideal
elements vanish. The resulting vector in \(R^I\) satisfies the fixed
linear equations \(\sum_i a_{ji}(g)v_i=v_j\). Every \(k\)-linear functional
on \(R\) therefore gives a fixed vector over \(k\), which vanishes by hypothesis. Linear
functionals separate points over a field, so the quotient is trivial.
`FormallyUnramified.of_hom_ext` concludes from this affine test.
