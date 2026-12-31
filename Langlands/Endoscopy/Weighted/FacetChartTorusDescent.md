# Descending a homomorphism from a split torus

`Chart.descendHom` is a pointwise criterion for applying
`Descent.GaloisHom.exists_hom`. Let $E/l$ be Galois with $E$ infinite, let
$T$ be a split torus over $l$, and let $G$ be an affine group scheme over
$l$. Suppose $f:T_E\to G_E$ has the following property. Whenever $x,y$ are
$E$-points of $T_E$ with $\chi(y)=\sigma(\chi(x))$ for every character
$\chi$ and some $\sigma\in\operatorname{Gal}(E/l)$, the corresponding
points of $G(E)$ satisfy $f(y)=\sigma(f(x))$. Then $f$ is the base change
of a homomorphism $T\to G$.

## Comparing with the descent datum

Over a general base change $p:S\to B$ and an endomorphism $a$ of $S$ over
$B$, `descentPoint` changes the structure map of a test scheme $U$ by $a$.
Given a morphism $d$ from $U$ to the resulting test object over $S$,
`actOver` precomposes the changed point by $d$. The identity
`descentPoint_comp_descentConjugate` gives

$$
  \operatorname{actOver}(f'(x))=f(\operatorname{actOver}(x)),
$$

where $f'$ is the descent conjugate of $f$. The lemma `descent_of_points`
reduces the descent square to showing that any $f'$ satisfying this
identity on the chosen test object equals $f$.

For $a=\operatorname{Spec}(\sigma)$ and the test algebra $E$, `testAut`
uses $\operatorname{Spec}(\sigma^{-1})$ as $d$. Projecting to the original
group scheme shows in `actPoint_eq` that `actPoint` acts by $\sigma^{-1}$
on coefficients. Every character of $T_E$ is obtained by base change
because $T$ is split. Naturality of character evaluation therefore gives
the same inverse action on all character values in `actPoint_character`.

Apply the hypothesis to $\sigma^{-1}$ and the points $x$ and
`actPoint σ T.toGrp x`. The identity for $f'$ now gives equality of the
images of $f(x)$ and $f'(x)$ under the inverse coefficient action.
`map_cancel` cancels this action. Finally `hom_ext` converts affine points
to sections and applies `IsSplitTorus.hom_ext_kpoints` over the infinite
field $E$. Thus $f'=f$, which gives the descent square needed by Galois
descent for homomorphisms.
