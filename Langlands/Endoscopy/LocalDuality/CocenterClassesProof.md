# The fundamental group and torsion coinvariants of a cocenter

`Langlands.Endoscopy.LocalDuality.cocenterClasses` proves
`CocenterClassesStatement` under its premise `TorusFundamentalStatement`.
Let $K$ be a separable closure of a field $F$, let $H$ be connected
reductive over $F$, and let $q:H\to T$ exhibit a torus as the fppf quotient
by the simply connected derived subgroup $D$. The proof works with this
supplied map $q$ in arbitrary characteristic.

## The map on integral fundamental groups

Write $a$ for `chosenChoice` of $H$, $i:A\hookrightarrow H$ for its maximal
torus, and $f=q\circ i$. Use the whole torus as a maximal torus of $T$.
The factorization through its identity inclusion lets
`algebraicFundamentalGroupMap` compute the map $m=\pi_1(q)$ on every
cocharacter representative. For $\nu\in X_*(A_K)$ it gives

$$
m([\nu])=c_T(f_K\circ\nu),
\qquad c_T=\texttt{torusToFundamental}:X_*(T_K)\longrightarrow\pi_1(T).
$$

Here $c_T$ includes the canonical comparison to the chosen presentation of
$T$. The proof uses the first clause of `TorusFundamentalStatement` to make
$c_T$ bijective.

For injectivity, suppose $m([\nu])=0$. Then $f_K\circ\nu=0$.
`cocenter_mem_corootImage` shows that $\nu$ belongs to the submodule divided
out in $\pi_1(H)$. Indeed, the derived group in $a$ is isomorphic to $D$
by `IsDerivedSubgroup.iso`. As it is simply connected, its central covering
from the semisimple group in $a$ is an isomorphism. The composite $j$ from
this cover to $H$ is therefore a closed immersion representing the full
kernel of $q$. By `kernelCompositeIntersectionIso` and symmetry of the
pullback, $\ker f$ identifies with the preimage torus `a.scTorus`, compatibly
with the projection to $A$. The map `CommGroupScheme.kernelLift` factors
$\nu$ through $\ker(f_K)$. Transporting this lift back through
`CommGroupScheme.kernelBaseChangeIso` and then to the preimage torus gives
an explicit preimage under `a.corootMap K`. Thus $[\nu]=0$.

For surjectivity, `cocenter_surjective` applies `cocenterQuotientExistence`
to obtain a quotient $r:H\to Q$ by $D$ for which $r\circ i$ is surjective
on integral cocharacters over $K$, since $K$ splits $A$. Affineness gives
the quasi-compactness needed by `FppfQuotientComparison.iso`. This yields
an isomorphism $e:Q\to T$ with $e\circ r=q$. Given a cocharacter $\mu$ of
$T_K$, lift $e_K^{-1}\circ\mu$ along $(r\circ i)_K$. The resulting
cocharacter maps to $\mu$ under $f_K$. The formula for $m$ and
surjectivity of $c_T$ now give surjectivity of $m$.

## Torsion in Galois coinvariants

`reductiveClassesMap` applies `torsionMap` to the Galois-equivariant map
$m$. The inverse of a bijective intertwining map is itself an intertwining
map. `torsionMap_leftInverse` checks the left inverse identity on
coinvariant representatives using `Coinvariants.map_mk`, then restricts
it to torsion. Applying this in both orders in `torsionMap_bijective` proves
bijectivity on the torsion subgroups of the coinvariants for
$\operatorname{Gal}(K/F)$, written multiplicatively.
