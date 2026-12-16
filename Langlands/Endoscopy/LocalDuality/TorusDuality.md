# Local Tate–Nakayama duality for tori

`TorusDualityStatement` states the torus duality used in Ngô §1.6.1, with
its naturality. Let $F$ be a nonarchimedean local field, $K$ a separable
closure and $\Gamma=\operatorname{Gal}(K/F)$. Neither a characteristic-zero
hypothesis nor a restriction to unramified tori occurs. The module uses
`TorusH1 F K T`, the cohomology classes represented by locally constant
left cocycles with values in $T(K)$, with multiplication induced by
pointwise multiplication. Write $D=X_*(T_K)$ and
$\widehat T=\operatorname{Hom}(D,\mathbb C^\times)$.

For every torus $T$, `TorusDualityAt` asserts finiteness of $H^1(F,T)$ and
$\pi_0(\widehat T^\Gamma)$ and gives two uniquely characterized isomorphisms
$$
 d\colon H^1(F,T)\simeq (D_\Gamma)_{\rm tors},\qquad
 e\colon\pi_0(\widehat T^\Gamma)\simeq
       \operatorname{Hom}(H^1(F,T),\mathbb C^\times).
$$
The characterizations `IsTorusClassMap` and `IsTorusDuality` require, for
every fixed point $\kappa$ and class $y$, that both
$\kappa(d(y))$ and $e([\kappa])(y)$ have precisely the graph specified by
`HasTorusValue`. This uses the exponential connecting cocycle on the left
of the cup with the torus cocycle, the local invariant and the positive
exponential $q\mapsto\exp(2\pi i q)$. See Kottwitz, *Stable trace formula:
cuspidal tempered terms* (1984), Lemma 2.2 and §3.1.2.2. The component group
uses the complex topology on the fixed points.

For every morphism $f\colon T\to U$, `TorusNaturalityAt` asserts existence
and uniqueness of the homomorphism on components carrying a fixed point of
$\widehat U$ to the component of its pullback along $f_*$ on cocharacters.
Under the two character isomorphisms it is precomposition with the map
$H^1(F,T)\to H^1(F,U)$ induced on actual point cocycles.

`TorusDualityReductionStatement` states the reduction to `FiniteTorusDuality`,
`TorusCupDescentStatement` and `ComponentDualityStatement`. A finite Galois
splitting field gives one class map. Descent compares all computations of
its character values. Restriction to torsion coinvariants then gives the
component isomorphism, and separation by finite characters determines the
class map. The reduction and the unconditional statement are both propositions
in this module.
