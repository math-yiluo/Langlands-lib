# Proof of the two character cancellations

`recollementSum` proves `RecollementSumStatement` for the two cases on
pp. 741–744 of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.6.10. The desired stable neighborhood is the one in
(16), p. 728. The proof uses one public lemma and two private ones.

**Pairs above adjustable families** (`exists_pair`). For an adjustable
family $q$ choose, at each place $v$, a representative $r_v$ with
parameter $q_v$ and a connected element $y_v\in H_v^0$ whose reduction is
the twist of $r_v$. By surjectivity of `assemble`, write the family $(y_v)$
simultaneously as the product of the localization of one global connected
element $z$ and connected Levi elements $t_v\in L_v^0$. Reduction kills
the latter (`levi`), and the comparison of `lift z` is the reduction of its
localization (`commute`), so $(\mathrm{lift}(z),r)$ belongs to `pairs` and
`family` maps it to $q$. When every family is adjustable this shows that
`family` is surjective, which is $J=\prod_v Q_v$ in (29).

**Orthogonality on the image of a projection** (`sum_projection`). Let
$\pi:S\to T$ be a surjective homomorphism of commutative groups with $T$
finite, $\chi$ a character of $S$ and $f$ a function on $T$ with
$f(\pi(s))=\chi(s)$ for all $s\in S$. If $\chi(a)\ne1$, translation by
$\pi(a)$ permutes $T$ and multiplies each summand by $\chi(a)$, so
$\chi(a)\sum_t f(t)=\sum_t f(t)$ and the sum vanishes.

**Detection of a nonidentity coordinate** (`detect`). If $e_v\ne1$ in the
finite commutative group $E_v$, a complex character of $E_v$ is nontrivial
on $e_v$ (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`). Lift
it through the surjective local dual map to some $a\in Q_v$. The family
equal to $a$ at $v$ and to the identity elsewhere has nontrivial
`normCharacter` value at $e$, since all other factors of the product are
trivial.

**The first assertion.** Take a pair above the given adjustable family
outside $\ker\chi$ (`exists_pair`) and apply `sum_projection` to the
surjection of `pairs` onto the image of `translation` and the pullback of
$\chi$ along `family`.

**The second assertion.** When every family is adjustable,
`exists_pair` makes `family` surjective. For the sums take the fiber $\{x : N(x)=N(\epsilon)\}$ as
neighborhood. Local constancy at $\epsilon$ makes it a neighborhood, and
invariance of $N$ under the stable relation makes it closed under that
relation. At each point $x$ of the fiber, $N(x)_v=N(\epsilon)_v\ne1$ at the
given place, so `detect` gives a family with nontrivial `normCharacter`
value at $N(x)$, and `exists_pair` a pair above it. Apply `sum_projection`
with this pair and the pullback of the character along `family` twice:
to the projection onto the image of `translation`, with the functions of
the statement evaluated at $x$, and to `family` itself, with the character
on $\prod_v Q_v$. Both sums vanish, which gives their equality in (28) on
this neighborhood without counting representatives.
