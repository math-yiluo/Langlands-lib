# Normalization and field-valued tests

This module reduces the split toral centralizer calculation to the
action of a constant normalizing point on a toral tangent. The
starting point is `commute_conj` in `ToralStabilizerConjugation`.
Write $i:T\to G$ for the pinned torus inclusion. Let $g\in G(A)$ fix
the image of a toral tangent at which the full root product is a unit.

## Normalization as a condition on all refinements

For $a:V\to\operatorname{Spec} A$ and $s,t\in T(V)$,
`commute_refinement` proves that $i(s)$ commutes with the conjugate of
$i(t)$ by $g|_V$. Both $a$ and the torus points factor through the
affinization of $V$ since their targets are affine. Apply the affine
identity over the global sections of $V$ and pull it back along the
unit of the affinization adjunction.

Applying this result again after every further refinement shows that
the conjugate of $i(t)$ belongs to the functorial centralizer of $T$.
By `maximalTorusCentralizer` this is the image of $T$ in $G$.
The same argument applies to $g^{-1}$. Thus `normalizes` gives
membership in the functorial torus normalizer.

## From fields to arbitrary rings

In `centralizes_of_fields`, assume a normalizing point of $G(A)$
centralizes $T$ after every map from $A$ to a field over $k$.
Choose split coordinates on $T$. By `TorusConjugation.actsBy_one_iff`
centralizing means acting by the identity exponent matrix. For each
point of $\operatorname{Spec} A$ use the residue field, with its
$k$-algebra structure induced through $A$. The map on spectra induced
by this algebra map agrees with the residue field morphism, so
`actsBy_congr` gives the identity action at that point. Rigidity
(`actsBy_of_forall_actsAtPoint`) gives the identity action over the
whole test scheme. This use of rigidity for normalizers allows
nonreduced and disconnected tests, including the empty spectrum.

## Constant representatives

Over a field $K$ the test scheme is connected. The pinned torus is
maximal split. By surjectivity in `relativeWeylGroupRestrict_bijective`
there is a normalizing point $n$ over $k$ such that $n_K^{-1}g$
centralizes $T$. It thus comes from $T(K)$ and fixes the vector.
Since $g$ fixes it, $n_K$ fixes it too. In `centralizes_of_constant`
the remaining hypothesis gives that such an $n$ centralizes the
torus. Multiplying back by $n_K$ proves the same for $g$.
