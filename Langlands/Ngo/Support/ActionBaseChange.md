# Base change for the cap on a proper family

`ActionBaseChangeStatement` concerns eight separated finite type schemes
$S,S',G,G',X,X',Z,Z'$ over a single field $k$ of prime characteristic
different from the coefficient prime $\ell$. All maps are over $k$.
Let $g:G\to S$ be smooth of relative dimension $d$ and $f:X\to S$ proper.
Suppose that $(p,q)$ and $(p,m)$ both exhibit $Z$ as $G\times_S X$.
Over $S'$ take the analogous two presentations with $f'$ proper. A map
between the diagrams consists of $r:S'\to S$, $h:G'\to G$, $t:X'\to X$
and $v:Z'\to Z$ commuting with all five structure maps. The squares of
$g$ and $f$ over $r$ must be cartesian.

Put $A=f_!\overline{\mathbf Q}_\ell$ and $H=g_!\overline{\mathbf Q}_\ell(d)[2d]$,
and use primes for the corresponding objects over $S'$. Take endomorphisms
$a$ of $g^*A$ and $a'$ of $g'^*A'$ satisfying the two `IsGeometricAction`
evaluation identities. Write $c$ and $c'$ for their integrals `actionIntegral`.
There exist an isomorphism $i:r^*A\simeq A'$ satisfying `IsEvaluationMap`
and a comparison of Tate sources preserving smooth trace. The induced
homology map $j:r^*H\to H'$ is invertible and
\[
 i\circ r^*c\circ\mu_{H,A}=c'\circ(1\otimes i)\circ(j\otimes 1),
\]
where $\mu$ is the tensor comparison of pullback.

This is a derived compatibility for the cap construction in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117. The
product presentations encode projection and action. Proper evaluation
compares the two endomorphisms, and base change for integration uses the
trace normalization of relative Künneth. The formulation needs no group law.
