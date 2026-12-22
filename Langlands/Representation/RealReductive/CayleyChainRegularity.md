# Regularity on complex roots at a Cayley wall

Let $\mathfrak h$ be a theta-stable Cartan with a real root $\alpha$ whose
inverse Cayley transform gives a compact Cartan. Let $Q$ have split space the
split part of $\mathfrak h$, and let $p$ be a form on the compact Cartan of
its zero Levi. `ParabolicPair.IsRegularOnComplexRoots` says that a root of
$\mathfrak h$ whose restriction to this Levi Cartan pairs to zero with $p$
must be real or imaginary. Thus the test concerns precisely the roots that
are neither real nor imaginary. The definition comes from separating the
possible types of roots in the restriction formula
`rootPairing_wallParameterLift_eq`.

`isRegularOnCompactRoots_wallParameterLift_iff` proves that the lift of $p$
by zero in the compact normal direction is regular on compact roots if and
only if both of the following hold.

* The form $p$ is regular on compact roots of the zero Levi.
* The form $p$ satisfies `IsRegularOnComplexRoots` for $\mathfrak h$ and $Q$.

## Proof

Write $\beta$ for the inverse Cayley root and $N$ for the compact normal.
The split Cartan parameter map carries $\beta$ to $\alpha$, as one sees by
evaluating on the root kernel and on the real coroot. The lifted parameter
is singular at $\beta$. If it is regular on compact roots, orthogonality of
singular roots in `CompactRegularSingularRoots` implies that each other
singular root outside $\pm\beta$ vanishes on $N$. Such a root corresponds
to an imaginary root on $\mathfrak h$. Compact regularity on the Levi follows
by `isRegularOnCompactRoots_wallLeviForm` after choosing a positive system.

Conversely, suppose a compact root $\gamma$ is singular for the lift. The
only real roots on $\mathfrak h$ are $\pm\alpha$ by
`realCartanRoot_eq_or_neg_of_compact_inverse`, and both transformed roots
are noncompact. Regularity on complex roots therefore forces $\gamma(N)=0$.
A vector in the $\gamma$ root space commutes with both root vectors in
`wallPlaneVector_mem`. Indeed, a nonzero bracket would give a singular root
$\gamma\pm\beta$ whose normal value coincides with that of $\pm\beta$.
The same classification of singular roots would force $\gamma=0$.

Adding the two bracket identities gives commutation with the real coroot.
Together with the common tangent equations this puts the vector in the
corresponding imaginary root space for $\mathfrak h$. By
`exists_zeroLeviComplexInclusion_eq` the vector comes from the zero Levi.
The inclusion intertwines the complexified Cartan involutions, so a nonzero
compact vector gives a compact Levi root. Its pairing with $p$ is zero, a
contradiction.

## Application to a chain

In `hasSignedCayleyChain_of_complexRoots` the inner chain has the specified
parameter transported to the identity component of the zero Levi. Its sum
of limits supplies compact regularity there. Transport back to the Levi and
apply the equivalence above, followed by `hasSignedCayleyChain_wallParameterLift`.
The step uses a parity eigenvector in the original discrete series and an
embedded coefficient constituent for the inner chain, as well as the nested
parabolic and imaginary exponent hypotheses of that theorem.
