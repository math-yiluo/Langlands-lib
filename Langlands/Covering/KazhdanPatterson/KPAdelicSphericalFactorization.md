# Spherical factorization in the Kazhdan–Patterson cover

At a tame place, compare an induced genuine function with the normalized
local spherical vector by the lifted Iwasawa decomposition. The torus
and unipotent laws and right level invariance reduce an evaluation on
\(muk\) to one on \(m\). If \(m\) lies outside the inducing subgroup, an
integral torus lift that fails to commute with \(m\) forces the value to
vanish by genuineness. This gives the one-place identity for a restricted
family when its component at that place is initially the identity.

`kpExceptionalSphericalFactor` evaluates the adelic function on a family with
the specified components at the exceptional places and the identity at every
other place. That family belongs to the restricted product because the set of
exceptional places is finite.

The global argument keeps the components at the exceptional places, the
places in a finite set witnessing right level invariance, and the finitely
many places where the family is outside the lifted level. Setting the other
components to one changes the covered element by right multiplication in
the product of the lifted levels away from the finite set witnessing
invariance. Applying the one-place identity at the retained places outside
the exceptional set gives the finite product. The normalized spherical
vectors equal one on the lifted levels at the omitted places, so this
product equals the indicated restricted product.

This argument gives a form of the spherical factorization used in
Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, p. 109.
`exists_kpAdelicSphericalFactorization` takes the inducing law, genuine
central action, and right level invariance as hypotheses. It also assumes
that each torus element outside the local inducing subgroup at a
nonexceptional place fails to commute with some integral torus lift.
