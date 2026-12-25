# Proof of the discrete character sum over simple endoscopic data

`heckeWeights` proves [HeckeWeightsStatement](HeckeWeights.md). This is the passage from (3.4.13) to (3.4.14) in Arthur, *The Endoscopic Classification of Representations*, pp. 151–153, followed by the vanishing assertion of Proposition 3.5.1. Compare Mok, arXiv:1206.0882v5, (4.3.25) and Lemma 4.3.6. Three results enter only as hypotheses of the statement: the trace expansion with multiplicities `HeckeMultiplicityStatement` of [HeckeMultiplicity](HeckeMultiplicity.md), the leading-orbit comparison `LeadingOrbitSumsStatement`, and the coefficient vanishing `HeckePositiveStatement` of [HeckePositive](HeckePositive.md). The proof uses no proof of these results. All the remaining steps are bookkeeping with sums over the index set.

Fix a simple family $J$ over the system $B$, a radius $t$ and a class $c$, and assume `Traceable`: for every simple datum $e$ and every test $f$ the discrete compression $R_e(f)$, the operator `(J.stage e).D.operator` at $(t,c)$, is trace class. Write $D_e$ for `(J.stage e).D`, $\Pi_e$ for the selected isotypic fibre `J.fibre t c e`, $m_e(b)$ for the multiplicity `D_e.mult b` and $\chi_{e,b}$ for the character `D_e.character b` of the chosen copy. Write $\iota_e$ for `B.iota e` and $w_e>0$ for the weight with $\iota_e=w_e$.

## Models

For an index $l=(e,b)$ with $b\in\Pi_e$, the third part of `HeckeMultiplicityStatement` for $D_e$ applies, because all compressions $R_e(f)$ are trace class. With the symmetries $\sigma$ of the stage it gives a test action $\pi$ with `D_e.Realizes b σ π`. Choosing one such $\pi$ for every index gives an element of `J.Models t c`. This is the first conclusion.

Now fix a choice $M$ of models and let $H$ be `J.expansion t c M`. Its term at $l=(e,b)$ and a compatible family $Y$ is
$$H.\mathrm{term}\,l\,Y=w_e\,m_e(b)\cdot\operatorname{tr}\bigl(\pi_l(Y_e)\bigr),$$
where $\pi_l$ is the model at $l$ and $Y_e$ is the member of $Y$ at $e$.

## The pieces

The private lemma `expansion_term` rewrites this term. The trace condition in `Realizes` gives $\operatorname{tr}(\pi_l(Y_e))=\chi_{e,b}(Y_e)$, where on the right $Y_e$ is viewed as an element of the full Hecke space, as in `HeckeSystem.representatives`. With $w_e=\iota_e$ the term is $\iota_e\,(m_e(b)\,\chi_{e,b}(Y_e))$.

The private lemma `expansion_piece` proves the identity `H.piece e Y = J.traced t c e Y` for every datum $e$ and every family $Y$. No boundedness assumption is used.

* If $e$ is not simple, every index has a simple coordinate different from $e$. So every summand of the piece is zero, and the piece is zero, as is `traced` by definition.
* If $e$ is simple, the second part of `HeckeMultiplicityStatement` applies to the trace class operator $R_e(Y_e)$ and gives
  $$\sum_{b\in\Pi_e}m_e(b)\,\chi_{e,b}(Y_e)=\operatorname{tr}R_e(Y_e)$$
  as a `HasSum` over the fibre. Multiplying by $\iota_e$ (`HasSum.mul_left`) and using `expansion_term`, the left side becomes the family of terms $H.\mathrm{term}\,(e,b)\,Y$. The map $b\mapsto(e,b)$ from $\Pi_e$ to the index set is injective (`sigma_mk_injective`). Outside its image the summand of the piece is zero, since an index $(e',b')$ with coordinate $e$ has $e'=e$ and is then in the image. By `Function.Injective.hasSum_iff` the summands of the piece have the same sum $\iota_e\operatorname{tr}R_e(Y_e)$, which is `traced` at $e$. Its `tsum` is therefore this value.

## Boundedness

The private lemma `expansion_bounded` derives `H.Bounded` from `J.Bounded`. By choice, `J.Bounded` gives for each simple datum $e$ and each Hecke bound $d$ at $e$ a finite set $U_e(d)\subset\Pi_e$ outside which $\chi_{e,b}$ vanishes on every symmetric test with bound $d$. Let $\beta$ be a family bound, with finite active set and a bound $\beta_e$ at each active coordinate. The finite set of indices is the dependent product (`Finset.sigma`) of the active simple data, taken as a `Finset` of the simple data by `Finset.subtype`, with the fibres $e\mapsto U_e(\beta_e)$. Let $Y$ be contained in $\beta$ and let $(e,x)$ be an index outside this set.

* If $e$ is active, then $x\notin U_e(\beta_e)$, and $Y_e$ has bound $\beta_e$ by containment. So $\operatorname{tr}\pi_{(e,x)}(Y_e)=\chi_{e,x}(Y_e)=0$ and the term vanishes.
* If $e$ is not active, then $Y_e=0$ by containment. The integrated operator of the zero test is zero by the field `integrated` of `TestAction`, and its `operatorTrace` is a sum of the zero diagonal entries $\langle b_j,0\rangle$ in the chosen Hilbert basis. This is the private lemma `TestAction.trace_act_eq_zero`. So the term vanishes.

## Positivity

The private lemma `expansion_pos` shows that under `FiniteMultiplicity` every coefficient $H.c\,(e,b)=w_e\,m_e(b)$ is positive. The first part of `HeckeMultiplicityStatement` turns finite dimensionality of the multiplicity space into $0<m_e(b)$, and $w_e>0$ is the field `positive`.

## Vanishing

Assume `J.Bounded`, `FiniteMultiplicity`, `H.Isolates` and $\sum_e \mathrm{traced}(e,Y)=0$ for every compatible family $Y$. By the identity of the pieces, $\sum_e H.\mathrm{piece}\,e\,Y=0$ for every $Y$. `HeckePositiveStatement`, applied with `LeadingOrbitSumsStatement` to the family system `J.system` and the expansion $H$, which is bounded by the previous section, then gives $H.c\,l=0$ for every index $l$. For a simple datum $e$ and $x\in\Pi_e$ the index $(e,x)$ would have positive coefficient by `expansion_pos`. This is impossible, so $\Pi_e=\varnothing$. Finally, for an arbitrary test $f$ the second part of `HeckeMultiplicityStatement` gives a `HasSum` over the now empty fibre with sum $\operatorname{tr}R_e(f)$. A function on an empty type has sum $0$ (`hasSum_empty`), and sums in $\mathbb C$ are unique (`HasSum.unique`), so $\operatorname{tr}R_e(f)=0$.
