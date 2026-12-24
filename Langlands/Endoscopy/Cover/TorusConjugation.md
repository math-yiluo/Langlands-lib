# Conjugation by the maximal torus

`TorusConjugationStatement` supplies the action used in T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.3,
Lemma 2.3.2, p. 21. The action itself makes sense for any maximal torus,
including one outside a rational Borel.

Let $k$ be a field with a topology making the ring operations continuous.
Write $j:T\to G$ for the chosen maximal torus, $p:C\to G$ for the simply
connected derived cover followed by the derived inclusion, and $i:U\to C$,
$d:U\to T$ for the maps from the preimage torus. There exists an algebraic
action of $T$ by automorphisms of $C$ whose evaluation
`torusConjugationPoints` is a jointly continuous action $\alpha$ on
rational points satisfying

$$p(\alpha(t)c)=j(t)p(c)j(t)^{-1},\qquad
\alpha(t)i(u)=i(u),\qquad \alpha(d(u))=\operatorname{Int}(i(u)).$$

These are the conditions `IsTorusConjugation` in the product presentation.
The last equality specifies the convention for inner automorphisms, with
$\operatorname{Int}(x)c=xcx^{-1}$.
