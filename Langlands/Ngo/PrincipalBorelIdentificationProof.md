# The positive Borel and its radical from a split pinning

`Langlands.Ngo.principalBorelIdentification` proves
`PrincipalBorelIdentificationStatement` over any field. Write \(T\) for the
split maximal torus of the pinning `p`, and \(\nu\) for `p.positiveGm`. We
use the sign for which the simple roots have positive pairing.

## The subgroup maps

The pairing of `p.positiveCocharacter` with each root is its height times
`p.positiveScale`, a strictly positive integer. Root heights are nonzero,
so the cocharacter is regular. The closed immersion `principalBorelHom p`
represents \(P(\nu)\). Applying `isGeometricBorel_of_regular_of_isSplitTorus`
shows that this parabolic is a geometric Borel \(B\).

By `SplitPinning.centralizer_positiveGm`, the range of the torus inclusion
is \(Z(\nu)\). Both \(Z(\nu)\) and the contracted subgroup \(U(\nu)\) lie
in \(P(\nu)\) on every test scheme. The representing property, through
`SubgroupFunctor.IsRepresentedBy.factorHom`, gives the maps from \(T\)
and \(U(\nu)\) to \(B\) with the required composites in \(G\). The first
map supplies the containment for the Borel pair. For the second map \(r\),
`dynamicGeometricUnipotentRadical` applies because its composite represents
\(U(\nu)\). As a closed subgroup of the affine group \(G\), \(B\) is affine,
so `IsGeometricUnipotentRadical.isUnipotentRadical` also gives the radical
property over the ground field for the same \(r\).

## Tangent spaces

Write \(V_m\) for the weight space of \(t\mapsto t^m\) under \(\nu\), and
\(\mathfrak g_j\) for `principalGrade p j`. The proof rewrites the subgroup
ranges using representability and applies `dynamicLie` to dual-number points
at the identity. This gives
\[
  \operatorname{Lie}U(\nu)=\sum_{m>0} V_m,\qquad
  \operatorname{Lie}B=\sum_{m\geq 0} V_m,\qquad
  \operatorname{Lie}Z(\nu)=V_0.
\]

For the first sum, `iSup_nat_succ_weightSpace_cocharacter` groups the
\(T\)-weight spaces by their pairing with the cocharacter.
`iSup_pos_weightSpace_eq_iSup_roots` restricts this sum to roots, and the
root datum of `p` indexes all of them. A root contributes exactly when
its height is positive, since the scale is positive in \(\mathbb Z\).
The lemma `iSup_positive_by_height` groups these roots by the value
\(j=n+1\) of the height, using \(n=j-1\) for the reverse inclusion. Thus
`principalUnipotentLie_eq_iSup` gives \(\sum_{j>0}\mathfrak g_j\), even
when the scale exceeds one.

For `principalBorelLie_eq_iSup`, split off \(V_0\) using `sup_iSup_nat_succ`.
The centralizer equality identifies \(V_0\) with the entire torus tangent
space, which is \(\mathfrak g_0\) by definition. Adjoining this term to
the positive sum gives \(\sum_{j\geq 0}\mathfrak g_j\).

Each pinned vector lies in its root space by `RootPinning.rootVector_mem`.
A simple root has height one, so every such vector belongs to
\(\mathfrak g_1\subseteq \operatorname{Lie}U(\nu)\). Closure under finite
sums gives the assertion for `principalPlus p`. For an empty root system
the positive sum is the zero submodule and the pinned sum is zero.

## Relation to Ngô's conventions

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`,
chooses a Borel through the torus and takes the sum of pinned simple-root
vectors in the Lie algebra of its radical. This proof recovers those data
from a root base and its pinning. The integer weight calculation is
independent of the characteristic bound used for the principal triple.
