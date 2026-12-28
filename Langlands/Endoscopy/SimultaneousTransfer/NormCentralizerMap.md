# The centralizer relation of a norm chart

`NormChart.CentralizerPair δ p u v` is a transparent abbreviation of
[`Transfer.CentralizerNorm.Graph`](../Transfer/CentralizerNorm.md) applied
to the chart and these four points. This graph gives the geometric equations
for matching neutral centralizer measures in [MatchingRows](MatchingRows.md).
The underlying conventions are those of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.1.8 pp. 11–12, I.1.10 pp. 13–14
and I.2.4 pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
A common diagram exhibits the twisted points $p,\delta$ with parameters
$t,\xi(t)$ and takes the ordinary group elements $u,v$ to $s,\xi(s)$
by the same two conjugators. The predicate itself imposes no centralizer
membership condition on $u$ and $v$.

`CentralizerPair.unique` is a consequence of this description over an
algebraically closed field of characteristic zero. Assume Weyl compatibility
and a `RegularModel` for $p$. For fixed $\delta,p,u$, any two such diagrams
give the same $v$. This gives uniqueness wherever the relation holds.
Existence and the local Haar measure condition remain separate.

## Proof

Transport the source regular model to both torus representatives. The change
$d=y'y^{-1}$ between target conjugators sends $\xi(t)$ to $\xi(r)$ for the
second parameter $r$. By [NormTargetRegular](NormTargetRegular.md) both
ordinary centralizers are the chart torus, so $d$ normalizes it. Lift the
Weyl action using the chart axiom at $d^{-1}$. The lift $z$ takes $t$ to a
parameter with the same image as $r$. The kernel argument of
[NormClass](NormClass.md) supplies a source torus correction $a$.

Now $zax'x^{-1}$ fixes the first source representative under twisted
conjugation. Strong regularity puts this element in the source chart torus.
Since the torus is commutative, conjugating the first $s$ by $z^{-1}$ gives
the second coordinate $s'$. Applying the same Weyl action at $s$ shows
$d\xi(s)d^{-1}=\xi(s')$. Undoing $y'$ gives the required equality.
