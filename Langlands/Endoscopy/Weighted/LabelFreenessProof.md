# Root detection and Levi Weyl freeness of toral labels

`Langlands.Endoscopy.Weighted.labelFreeness` proves `LabelFreenessStatement`
for every list $l$ of depths and toral vectors over a field $k$. The three
parts of the statement are proved as follows.

## Detection from exhaustion

The successive reductions of Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §7.1, remove at each step
the roots on which the new leading vector is nonzero. Both `ToralSteps` and
`ToralFlag` follow this rule, with active set `remainingRoots S Z` after
reading an entry $(r,Z)$. Both also require the active set to be empty when the
list ends.

The private lemma `detects_of_exhaustion` handles both conditions at once, by
induction on the list with the active set $S$ generalized. Let $i\in S$. For the
empty list the active set is empty, which contradicts $i\in S$. For a list
$(r,Z)::l'$, either $Z(\alpha_i)\ne 0$ and the head entry detects $\alpha_i$, or
$Z(\alpha_i)=0$. In the second case $i$ belongs to `remainingRoots S Z`. The
tail $l'$ satisfies the same condition with this smaller active set: for
`ToralSteps` with the projected vector $Y$, for `ToralFlag` with the next derived
toral space. The induction hypothesis then gives an entry of $l'$ that detects
$\alpha_i$.

The first part applies the lemma with $S$ equal to all roots, which is the
starting set of `ToralSteps P Set.univ X l`. The second part applies it to the
third component of `ToralAdmissible l`, which is `ToralFlag Set.univ Set.univ l`.

## Trivial stabilizer

The private lemma `fixed_entry` unfolds `weylLabel` as a map over the list. If
`weylLabel w l = l` then `weylPoint w Z = Z` for every entry $(r,Z)$ of $l$.
Since `weylPoint w Z` is $Z\circ w^{-1}$, this means $Z(wx)=Z(x)$ for every
integral character $x$.

The private lemma `detects_free` takes $w\in$ `leviWeyl D S` with
`weylLabel w l = l`. By `leviWeyl_le` and `leviWeyl_univ`, $w$ is the weight
action of some $g$ in the ambient Weyl group `D.datum.weylGroup`. If $g=1$ then
$w=1$. Otherwise `Langlands.Ngo.exists_root_sum_pow_smul_eq_zero` gives a root
$\alpha$ with
$$
\sum_{n=0}^{\operatorname{ord}(g)-1} g^n\alpha = 0 .
$$
Detection gives an entry $Z$ of $l$ with $Z(\alpha)\ne 0$. Induction on $n$
gives $Z(g^n x)=Z(x)$. Applying $Z$ to the vanishing sum yields
$$
0=\operatorname{ord}(g)\, Z(\alpha)
$$
in $k$. By `orderOf_dvd_natCard`, $\operatorname{ord}(g)$ divides the order of
the ambient Weyl group. That order is a unit in $k$, so its divisor is a unit as
well. Hence $Z(\alpha)=0$, a contradiction.

## Injectivity

For the third part let $a,b\in$ `leviWeyl D S` have the same image. By
`weylLabel_mul` and `weylLabel_one`, the element $a^{-1}b$ fixes $l$.
`detects_free` gives $a^{-1}b=1$, so $a=b$. The argument works for every root
subset $S$, because the root used comes from the ambient root system and the
unit hypothesis is on the order of the ambient Weyl group.
