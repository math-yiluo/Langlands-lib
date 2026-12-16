# Projection of incidence conditions checked on geometric fibres

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 5.7.2,
printed pp. 103–104 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
a configuration of $n$ points contributes $n$ parameters when projecting
an incidence locus to the Hitchin base. This module states two general
inequalities for that calculation. It uses coheight, the supremum of
lengths of chains of strict generalizations starting at a scheme point.

`IntegralCoheightStatement` says that an integral morphism $g$ satisfies
$\operatorname{coht}(x)\leq\operatorname{coht}(g(x))$. Incomparability
of primes ensures that all strict steps in such a chain remain strict.
In particular this applies to the projection after extending a field to
an algebraic closure, including an infinite algebraic extension.

For `IncidenceProjectionStatement` take a scheme $Z$ with maps $p:Z\to A$
and $q:Z\to C$, where $A$ is locally noetherian and $p$ is smooth of
relative dimension $n$. Choose any $c\in C$, an integral map
$g:T\to Z_c$ to the scheme fibre of $q$, and a flat evaluation $e:T\to J$.
For $x\in T$ let $z\in Z$ be the image of $g(x)$. The statement gives

$$
\operatorname{coht}(e(x))\leq \operatorname{coht}(z)
\leq \operatorname{coht}(p(z))+n
$$

and thus a lower bound $d$ at $p(z)$ whenever the lower bound at $e(x)$
is $d+n$. The first comparison uses flat going down, the integral
inequality and the embedding of the fibre. The second uses the height
inequality along $p$ and the bound $n$ on the dimension of each fibre of
$p$. It does not require the restriction of $p$ to the incidence locus
to be smooth.

In the intended application $Z$ is the product of the parameter scheme
with the configuration space, $T$ is a geometric fibre over the
configuration and $J$ is a product of jet spaces. One may test points
with values in extensions of the algebraic closure of the configuration
residue field, taking their images in $T$ and $J$ as scheme points. The
integrality assumption is on $T\to Z_c$, so these further extensions
may be transcendental. Neither a construction of the evaluation maps
nor their flatness is asserted here. This module contains statements
without proofs.
