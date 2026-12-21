# Localization of two-term Weil classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5 (1), pp. 1234–1235, distinguish endoscopic pairs by a local
pair and a character over a splitting field. `WeilLocalization.Statement`
gives the cohomological step of this argument at a finite place, also used
in X.7.6, p. 1236.

Let $F$ be a number field and $E/F$ a finite Galois layer in an algebraic
closure. Use a `WeilMapSystem` $S$ and the projection
$q:W_F\to W_{E/F}\to\Gamma=\operatorname{Gal}(E/F)$, denoted by
`projection S E`. Fix a finite place $p$ with only one place above it
in $E$, the condition that $E\otimes_F F_p$ is a field. For a local Weil
map $j:W_{F_p}\to W_F$ in the sense of `WeilMapSystem.IsLocalWeilMap`,
the first assertion is surjectivity of $q\circ j$.

## Coefficient and sign conventions

`Terms` gives an equivariant homomorphism $d:A\to B$ of abelian groups
with $\Gamma$-actions. In X.7.5 the complex is

$$
 \widehat T/\widehat T^{\widehat\theta,0}
 \xrightarrow{1-\widehat\theta} \widehat T/Z(\widehat M).
$$

The calculation works for arbitrary such coefficients. `Cocycle` and
`Equivalent` use the right action of vol. 1, I.1.12, pp. 17–18. In the
notation $g(a)=q(g)(a)$, a pair $(f,b)$ has continuous $f:W_F\to A$ and
satisfies

$$
 f(gh)=f(g)g(f(h)),\qquad g(b)=b\,d(f(g)).
$$

Changing the pair by $a\in A$ gives
$(g\mapsto a^{-1}f(g)g(a),\ b\,d(a))$. `H10` is the set of classes for
this equivalence. Only continuity of $f$ uses a topology on the coefficients.

## Detection and finiteness

`localize` pulls the pair back along $j$. `character` restricts $f$ to
$\ker q$, the subgroup over the splitting field. Its action is trivial, so
the restriction is a continuous homomorphism independent of representative.
The two maps together are injective on `H10`. Consequently a set of global
classes is finite if and only if the sets of local classes and restricted
characters are both finite.

This isolates the argument after passage to cocycles. The association of
endoscopic pairs to classes, the smaller target $\widehat U$ of their
restrictions, and the arithmetic bounds on the two images are separate
inputs to the finiteness argument for those pairs.
