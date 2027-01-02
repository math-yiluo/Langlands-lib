# Twisted stabilization from the nonzero transferred pairs

`heckeTransferred` proves [HeckeTransferredStatement](HeckeTransferred.md).
The proof combines the assumed [realization](HeckeRealization.md) and
[comparison](HeckeHypothesis.md) statements with their respective laws.
The spectral identity on pairs, the discrete model and the separate trace
estimates on the nonzero pairs remain hypotheses.

## Constructing the forms

Apply the chart law with the level and unit laws to obtain an equivalence
$e$ from Hecke tests to adelic tests preserving the underlying function.
At every $V\supseteq X.V$, `HeckeTransferred.display` takes precisely the
pairs $(\nu,c)$ for which the coefficient vector `S.part d V ν c` is
nonzero. The spectral identity and the common target in `Alignment` give a
Satake family realizing each such $c$. The central action and the chart
give compatibility of this family with the Hecke tests.

Apply `HeckeRealizationStatement` to these displays with the specified
bounds on the main term and on each proper term, inversion on the canonical
split centre and the realization by $M$. The unit sum, level sum, regrouping,
origin and fixed-radius laws come from `HeckeHypothesis.Laws`. This gives
linear forms $I_t$ and level expansions $R_t$ with
$$
 I_t(f)=\texttt{HeckeRegroup.piece}\;S\;N\;d\;t\;(e f)
$$
and `ExpandsAt X.V (I t) (R t)` for every real $t$. It also gives the
cofinal comparison `AtLevels` for the same forms.

## Stabilization and evaluation

Restrict the expansion assertion to $t\geq 0$ and pass it and `AtLevels`
to `HeckeHypothesisStatement`. Use the given product and orbital charts,
inversion, ordinary diagram inputs, admissibility, model realization,
spectral inputs, size compatibility and spectral identity. The comparison
gives triviality of the height space, the coefficient and distribution
equalities, the pair trace identity, transfer and equality of weights.
It gives `P.system.Stabilizes I R P.forms` and, for every $t\geq 0$,
`P.Identity t (I t)`. In particular, for every matching family $g$ on a
Hecke test $f$,
$$
 I_t(f)=\sum_j \iota_j\,P.\mathrm{forms}(t,j)(g_j),
 \qquad \iota_j=B.\mathrm{weight}(j).
$$

The comparison also supplies `Evaluation` using an equivalence $e'$.
For each $f$, `Evaluation.same` and the chart equation identify the
underlying functions of $e'f$ and $ef$ with that of $f$. Subtype
extensionality gives $e'f=ef$, so the entire evaluation, including the sum
over nonnegative radii and the comparisons at levels with outside units,
holds for the same $e$ used in the realization.

## Independence of the display

Fix any display $U$ at $V$ and any real $t$. Apply
`HeckeTransferred.all_displays` with the original displays and the shell
and expansion equations for $I,R$. This gives a displayed expansion $Q$
satisfying `HeckeDisplayed.AtShell`. If $p$ sends a displayed pair on the
shell to its compatible Satake family, then for each level test $f$,
$$
 R_t(V,f)(b)=\sum_{a\in\operatorname{supp}Q(f),\ p(a)=b} Q(f)(a).
$$
Indeed, replacing the display at $V$ gives another expansion of the same
form, and uniqueness at the common level identifies its pushforward
`(Q f).mapDomain p` with $R_t(V,f)$. This applies even when $U$ includes
zero parts. The lemma also gives `AtRadius` for the selected operators
when the separate component bounds hold on $U$. Cancellation in a combined
trace alone would give no such bounds on the individual terms.
