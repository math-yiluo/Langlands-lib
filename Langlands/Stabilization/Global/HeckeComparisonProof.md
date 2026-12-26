# Stable Hecke components and comparison at a fixed radius: proof

`Langlands.Stabilization.Global.heckeComparison` proves
[`HeckeComparisonStatement`](HeckeComparison.md), the Lean form of Arthur,
*The Endoscopic Classification of Representations*, §3.3, Lemma 3.3.1(a)–(b)
and (3.3.8)–(3.3.10). The four premises `HeckeLevelsStatement`,
`HeckeDescentStatement`, `HeckeTermStatement` and `HeckeSumStatement` are
hypotheses of the statement. The proof uses the first, second and fourth
directly and passes the third on to `HeckeSumStatement`. Besides these it uses
only `HeckeSpectrum.ExpandsAt.project` from the module `HeckeInterpolation`.
The three assertions are proved separately as
`HeckeStage.stableExpansion_of_reduction`, `HeckeStage.grouped_of_expands`
and `HeckeStage.comparison`.

Throughout, a level expansion `ExpandsAt X.V I P` gives spherical closure of
the levels: for $S\supseteq V$, a spherical test $h$ and a level test $f$, the
clause `eigen` provides a level test whose underlying function is the
convolution of $f$ by $h$ (`closed_of_expandsAt`). This is the closure
hypothesis of `HeckeSumStatement`. Two level tests with the same underlying
function are equal, so the test produced by `eigen` is the unique level test
with that function.

## Stable expansions

The first assertion is proved by induction on `HeckeStage.StableReduction`.
Its single constructor provides an auxiliary system $B$ of proper data, a form
$I$ with a level expansion $P$, the stable form $L$, forms $L'_e$ with
`B.Total (I - L) L'`, stability of $L$, `Spherical`, admissibility of $B$, and
reductions of every $L'_e$. The induction hypothesis gives stable expansions
$(P'_e,A'_e)$ of every $L'_e$; they are chosen with `choose`.

**Subtraction.** `HeckeSumStatement` applied to $B$, the form $I-L$ and the
expansions $(P'_e,A'_e)$ gives a level expansion $P_1$ of $I-L$. Put
$P_0(S)=P(S)-P_1(S)$. Then `ExpandsAt X.V L P_0` holds.

* The total of $P_0(S)(f)$ is $I(f)-(I-L)(f)=L(f)$, by
  `Finsupp.sum_sub_index`.
* At a Hecke bound $b$, the support of $P_0(S)(f)$ lies in the union of the two
  finite sets of labels given for $P$ and $P_1$, by `Finsupp.support_sub`.
* For a spherical test $h$ the two `eigen` clauses produce level tests with the
  same function, hence the same test $g$. Subtracting the two eigenvalue
  identities gives $P_0(S)(g)(c)=\widehat h(c)\,P_0(S)(f)(c)$.

`HeckeDescentStatement` (its existence clause, using `X.levels`) then gives a
global expansion $A_0$ with `Expands X.V L P_0 A_0`.

**Stability at a level** (`HeckeStage.stableAt_of_expandsAt`). Let $L$ be
stable, let `X.Spherical` hold and let `ExpandsAt X.V L P` hold. Fix
$S\supseteq V$, level tests $f,g$ with equal stable orbital evaluations, and a
label $c$. Apply `ExpandsAt.project` to $f$ with $q=\mathrm{id}$, the value
$c$ and the extra finite set given by the support of $P(S)(g)$. It provides a
spherical test $h$ and a level test $u$ equal to the convolution of $f$ by $h$,
with $L(u)=P(S)(f)(c)$, such that $\widehat h$ is the indicator of $c$ on the
support of $P(S)(g)$. Let $w$ be the level test equal to the convolution of $g$
by $h$. By `eigen`, the coefficients of $w$ are those of $g$ multiplied by
$\widehat h$, so their support lies in the support of $P(S)(g)$, and summing
with `total` gives $L(w)=P(S)(g)(c)$ (`apply_convolve_eq`). By `Spherical`,
$u$ and $w$ have equal stable orbital evaluations, and stability of $L$ gives
$L(u)=L(w)$. Hence $P(S)(f)(c)=P(S)(g)(c)$ for every $c$.

**Global stability** (`HeckeStage.stable_of_stableAt`). Two tests $f,g$ of the
global module have Hecke bounds $b_f,b_g$ by the definition of the module. The
second clause of `HeckeLevelsStatement`, for the level family `X.U.K` with
`X.levels`, gives sets $S_f,S_g\supseteq V$ beyond which all tests with these
bounds lie in the level spaces. So $f$ and $g$ lie at the common level
$S=S_f\cup S_g\supseteq V$ (`exists_common_level`). If their stable
evaluations agree, stability at the level $S$ gives equal level coefficients,
and the clause `group` of `Expands` turns these into $A(f)=A(g)$.

Applied to $P_0$ and $A_0$ these two steps give the remaining fields
`stableAt` and `stable` of `StableExpansion L P_0 A_0`.

## Regrouping

For the second assertion let `Expands X.V I P A` hold and let $q$ be a map out
of the compatible classes. By definition `regroup q A f` is
`Finsupp.mapDomain q (A f)` and `component q A c f` is its value at $c$.

* `total`: summation commutes with `mapDomain`
  (`Finsupp.sum_mapDomain_index`), and the total of $A(f)$ is $I(f)$.
* `bound`: for a bound $b$ with label set $C$ for $A$, the image of $C$ under
  $q$ bounds the regrouped supports (`Finsupp.mapDomain_support`).
* `fibre`: unfolding `Finsupp.mapDomain` as a sum of `single`s and evaluating
  at $c$ gives the sum of the coefficients of $A(f)$ over $q^{-1}(c)$; an empty
  fibre gives zero.
* `stable`: if $A$ is stable, equal stable evaluations give $A(f)=A(g)$, hence
  equal components.

## Comparison

For the third assertion let `ExpandsAt X.V I P`, `B.Admissible` and
`B.Total I L` hold. `HeckeDescentStatement` applied to $I$ and $P$ gives the
unique $A$ with `Expands X.V I P A`, and its last clause gives automorphic
support of $A$ whenever $P$ has automorphic support. The hypothesis that the
auxiliary forms have stable reductions is not used in this part of the proof.

Now let $(P'_e,A'_e)$ be any stable expansions of the auxiliary forms.
`HeckeSumStatement` applied to $B$, $I$, $L$ and these expansions gives a level
expansion $P_2$ and a global expansion $A_2$ of $I$ satisfying
`B.LevelIdentity P_2 P'`, `B.ClassIdentity id A_2 A'` and
`B.ClassIdentity q A_2 A'` for every $q$. The uniqueness clause of
`HeckeDescentStatement`, applied with $V'=V$ to the two level expansions $P$
and $P_2$ of $I$, gives $P(S)=P_2(S)$ for every $S\supseteq V$. Since `Expands`
only refers to such $S$, $A_2$ is also a global expansion over $P$, and
uniqueness of the global expansion gives $A_2=A$. `LevelIdentity` also only
refers to levels $S\supseteq V$, so it transfers from $P_2$ to $P$. The class
identities are then those given by `HeckeSumStatement`.

The main theorem `heckeComparison` assembles the three assertions. It has the
universe parameters `u` (the index types of the systems) and `v` (the targets
of the regrouping maps) of `HeckeComparisonStatement`, and depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.
