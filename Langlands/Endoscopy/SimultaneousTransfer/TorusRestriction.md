# Restricting the twisted adjoint action to an enclosing torus

Let $p$ be strongly regular in the sense of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.3, p. 5.
Write $a=\operatorname{Int}(p)\circ\alpha$ and let $Z$ be the full
fixed subgroup in its `RegularModel`. Fix an [enclosing torus](CentralizerTorus.md)
$Z\xrightarrow{j}T\xrightarrow{t}G$. A `Restriction` is an endomorphism
$f$ of $T$ such that $t\circ f=a\circ t$. We derive the following
properties for connected reductive $G$ and $\alpha$ of finite geometric
outer order.

1. Over the algebraic closure, `geometric_direction` exhibits a cocharacter
   $\chi$ fixed by $a$ with centralizer exactly $T$. Start with the fixed
   regular cocharacter from the [invariant Borel pair](InvariantBorel.md).
   It factors through $Z$ and hence $T$. Thus $T$ is contained in the
   centralizer of $\chi$, which is the maximal torus of the pair. Maximality
   of $T$ after base change gives equality.
2. Since $a$ fixes $\chi$, it preserves its centralizer. Flat descent of
   the inclusion of subgroup functors then gives the required factorization
   over the ground field (`exists_restriction`).
3. Whenever $a^n$ is geometrically inner, its conjugating point centralizes
   $\chi$ and hence belongs to $T$. Conjugation by it is trivial on $T$
   because the torus is commutative. This equality descends (`power_fixes`).
   Cancelling the inclusion $t$ gives $f^n=1$ (`iter_eq_id`), where `iter`
   denotes iteration by composition. Every iterate fixes the inclusion
   of $Z$ (`fixed`) since $a$ already fixes this subgroup.

These facts allow a norm over a period of $f$ to be formed on the actual
enclosing torus over the ground field.
