# Geometric action and change of product coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, printed
p. 117, defines the cap operation using an action on a product and the
Künneth isomorphism. `GeometricShearStatement` gives an auxiliary
comparison for proper parameters, before integration against a trace.

Work with separated schemes of finite type over a field of prime
characteristic different from $\ell$, with bounded constructible
$\overline{\mathbf Q}_\ell$ complexes. Let $g:G\to S$ and $f:X\to S$
be proper. Assume $(p,q)$ and $(p,m)$ both identify $Z$ with the fibre
product of $g$ and $f$, where $p:Z\to G$ is fixed. Write
$A=f_!\mathbf1_X$, $T=\mathbf1_G(d)[2d]$ and $H=g_!T$ for a natural
number $d$.

Let $a$ be an endomorphism of $g^*A$ satisfying `IsGeometricAction`.
Thus evaluating $p^*a$ along $m$ agrees with evaluation along $q$.
The assertion gives an automorphism $e$ of $H\otimes A$ with forward
map `projectedEnd`, namely
$$
H\otimes A \simeq g_!(T\otimes g^*A)
\xrightarrow{g_!(1\otimes a)} g_!(T\otimes g^*A)\simeq H\otimes A
$$
using the projection formula and its inverse. This automorphism satisfies
`IsProductShear`. For every identification $r:p^*T\simeq\mathbf1_Z(d)[2d]$,
Künneth in the $m$ coordinates after $e$ equals Künneth in the $q$
coordinates followed by transfer along $fq=fm$. Both Künneth maps use
that same $r$.

The comparison arises by expressing each Künneth map via its proper
adjunctions as in `KunnethTransposeStatement`. On the product the
required compatibility then amounts to the defining evaluation identity
for $a$. No group law or choice of smooth trace enters this statement.
