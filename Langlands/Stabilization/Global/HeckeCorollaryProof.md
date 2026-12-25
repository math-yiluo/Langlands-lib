# Proof of the global comparison at a parameter

`heckeCorollary` proves [HeckeCorollaryStatement](HeckeCorollary.md). This is the specialization step of Arthur, *The Endoscopic Classification of Representations*, Corollary 3.3.2, p. 144, and of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 93–94. The proof assumes the five hypotheses of the statement: the Hecke level, descent, transfer term, sum and comparison statements. It uses the level statement directly and passes the descent, term and sum statements on to the comparison statement, which supplies the fixed-radius expansions and identities. The rest consists of choices and definitional unfoldings.

## The radius of a parameter

`HeckeParameter.t_nonneg` shows $t(\psi)\geq 0$. By definition, `P.t ψ` is `imaginaryInfinitesimalNorm`, which is a real square root, so `Real.sqrt_nonneg` applies. This is the first conclusion. It also lets every later step evaluate the expansions at the radius $t(\psi)$, where they are defined by the comparison.

## Choosing the expansions once

`HeckeSystem.expansions_specializes` works on any stage $X$ with a system `B`, and `B.Stabilizes I R L` is the hypothesis. It produces one triple $C, R', C'$ that satisfies `B.Expansions` and `B.Specializes P q C C'` for every map $q$ from the classes of $X$ to those of the ambient stage $Z$.

- For $t\ge 0$ and each datum $e$, the first conjunct of `HeckeComparisonStatement` on the stage `B.Y e` turns the inductive reduction of $L^e_t$ given by `Stabilizes` into a stable level and class expansion of $L^e_t$.
- For $t\geq 0$, the third conjunct of `HeckeComparisonStatement` on $X$ applies to `I t`, `R t` and `L t`. Its inputs are the trace expansion, admissibility, the total identity and the reductions, all supplied by `Stabilizes`. It gives an invariant class decomposition $C^0_t$ with `Expands`, the automorphic support implication, and, for every choice of stable expansions, the level identity and the class identities for every class map into a type in `Type`.
- `choose` makes these choices for each $t\ge0$. Then $R'_t$, $C'_t$ and $C_t$ are the chosen values for $t\geq 0$ and zero for $t<0$. All the conditions of `Expansions` and `Specializes` concern only $t\ge 0$.

The four fields of `B.Expansions` follow from these choices. The level identity is the one the comparison gives for the chosen stable expansions $R'_t, C'_t$.

## Specialization along a class map

Fix $q$. Its target is the set of classes of $Z$, which lies in `Type`, so the comparison applies with the universe parameter $0$.

- `classes`: at each $t\ge 0$ this is the class identity of the comparison for $q$.
- `stable`: by definition, the stable summand `B.contribution P q C' ψ e` is the component at $c(\psi)$ of $C'_{t(\psi)}{}^e$, regrouped along $q$ composed with the class map of the transfer for $e$. That decomposition is stable by the `stable` field of `StableExpansion` at $t(\psi)\geq 0$. `HeckeStage.component_stable` shows that a component of a stable decomposition is stable: equal stable orbital evaluations give equal decompositions, hence equal coefficients.
- `level`: `HeckeParameter.form_apply` and `HeckeSystem.contribution_apply` hold by definition. They write `P.form q C ψ` and each stable summand as the coefficient of $c(\psi)$ in a `Finsupp.mapDomain`, the latter in the class term `(B.M e).classTerm q`. At an admissible level $S$ with matching tests, evaluate the class identity for $q$ at $t(\psi)$ on $c(\psi)$. The left side is `P.form q C ψ` at the test. On the right, `Finsupp.finsetSum_apply` and `Finsupp.smul_apply` give $\sum_{e}\iota_e$ times the coefficient of $c(\psi)$ in the class term of $e$. This is the sum of the stable summands.
- `full`: let $f$ be a global test, matched by $g_e$ for every $e$. The test space requires a Hecke bound for $f$. The second conjunct of `HeckeLevelsStatement` gives a level $S\supseteq V$ that contains every test with that bound, so $f$ is the inclusion of a test $f_S$ at level $S$. For $e$ outside `B.active S`, the `inactive` field of admissibility gives `(B.M e).orbital f = 0`. Matching then gives zero stable orbital evaluations of $g_e$, which equal those of $0$. By stability, the summand at $e$ equals its value at $0$, which is $0$. So the summands vanish off the finite set `B.active S`, which gives the finite support. `hasSum_sum_of_ne_finset_zero` gives the sum over `B.active S`, and the `level` field at $S$ identifies that sum with `P.form q C ψ f`.

## The two stages

`heckeCorollary` takes $q=\mathrm{id}$ on the ambient stage $Z$, which gives `B.Specializes P id C C'`. On a stage $X$ it takes $q$ to be the class map `ξ.transfer.val` of each `ξ : HeckeTransfer X.U X.D Z.U Z.D`. The expansions are chosen before $\xi$ is fixed, so the same $C,R',C'$ serve every $\xi$, in particular both unitary embeddings.

## The single family on the ambient stage

`HeckeSystem.single_of_expansions` derives `P.Single M R C` from `P.Classifies M` and the condition `AutomorphicAt Z.V M (R t)` at every $t\ge0$.

- Classes in the support: by the `support` field of `Expansions`, every class in the support of $C_t(f)$ lies in the automorphic classes. By the second part of `Classifies`, such a class is $c(\psi)$ for some $\psi$. It is unique by injectivity of $c$.
- At a level $S\supseteq V$, the set $T$ of automorphic families at $S$ with class $c(\psi)$ has at most one element, by the third part of `Classifies`: `classOf` is injective on the automorphic families at $S$.
- Since $t(\psi)\ge0$, the `group` field of `Expands` gives $C_{t(\psi)}(f) = $ `Finsupp.mapDomain classOf` $(R_{t(\psi)}(S,f))$ for $f$ at level $S$. With $q=\mathrm{id}$ (`Finsupp.mapDomain_id`), `P.form id C ψ` at $f$ is the coefficient of $c(\psi)$ in this push-forward. The support of $R_{t(\psi)}(S,f)$ consists of automorphic families, and `classOf` is injective there. So for $a\in T$, `Finsupp.mapDomain_apply'` collapses the coefficient to $R_{t(\psi)}(S,f)(a)$. If $T$ is empty, $c(\psi)$ is not the class of any family in the support, and `Finsupp.mapDomain_of_notMem_image_support` gives $0$.
