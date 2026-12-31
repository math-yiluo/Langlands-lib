# Tate–Nakayama duality at an infinite place

`Arch.TorusDualityStatement` is a cohomological input to the pairings in
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§§3.2 and 3.4. It states duality in terms of the sign representative of
[ArchFactors](ArchFactors.md). Let $F$ be a characteristic-zero field
isomorphic as a field to $\mathbb R$ or $\mathbb C$, let $K$ be any separable
closure and put $\Gamma=\operatorname{Gal}(K/F)$. No topology on $F$ is
needed. For each torus $T$ over $F$ write $X=X_*(T_K)$,
$\widehat T=\operatorname{Hom}(X,\mathbb C^\times)$ and
$C_T=\pi_0(\widehat T^\Gamma)$.

`TorusDualityAt` asserts that $H^1(F,T)$ and $C_T$ are finite, with unique
isomorphisms
$$
 d\colon H^1(F,T)\simeq (X_\Gamma)_{\rm tors},\qquad
 e\colon C_T\simeq\operatorname{Hom}(H^1(F,T),\mathbb C^\times)
$$
satisfying `IsTorusClassMap` and `IsTorusDuality`, respectively. For each
fixed character $\kappa$, class $y$ and unit $v$, these conditions say
that $\kappa(d(y))=v$ and $e([\kappa])(y)=v$ are each equivalent to
`HasSignValue F K T κ y v`. Cohomology uses locally constant cocycles.

For each $f\colon T\to U$ of tori, `TorusNaturalityAt` asserts that there is
a unique homomorphism $C_U\to C_T$ induced by pulling back fixed characters
along $f_*$ on cocharacters and intertwining the indicated $e$'s with
pullback along $H^1(f)$. `SignDescentAt` asserts equality of any two sign
values for $y$ and $H^1(f)y$ at compatible fixed characters. This includes
independence of representatives when $f$ is the identity.

The formulation specializes the class and component descriptions in
[local duality](../LocalDuality/TorusDuality.md) to cyclic Tate cohomology
at infinity. In the real case the nontrivial automorphism acts by $s$ on
$X$. A norm-zero $x$ represents a torsion coinvariant, and the cocycle
with value $x(-1)$ at $s$ is its image under the cyclic Tate map. Hence
$\kappa(x)$ gives the evaluation on the class. See the calculation with
an algebraic closure in [RealTorusPairing](../../Stabilization/Elliptic/RealTorusPairing.md).
The complex case has trivial Galois group, so $x=0$ and all values are one.
The component description comes from restricting fixed characters to
torsion coinvariants. The formula commutes with $f$ by evaluation of
$f_*x$ at $-1$. This module states the result.
