# Trace of the packet direct sum

`factorModel` proves `FactorModelStatement` by taking the finite product of the packet's representation spaces, one for each occurrence. Repeated labels therefore contribute separate terms. The carrier lies in universe `max o r` for occurrences in `Type o` and spaces in `Type r`.

## The trace on a finite product

For `finiteRankPi`, let $i_j$ and $p_j$ denote the coordinate inclusions and projections. Given finite-rank endomorphisms $T_j$ of complex vector spaces $Z_j$, the sum $\sum_j i_j T_j p_j$ has finite rank and acts coordinatewise on $\prod_j Z_j$. Each $T_j p_j$ has finite-dimensional range, so `FiniteRankEnd.trace_comp_of_hasNoetherianRange` gives

$$
\operatorname{tr}(i_j T_j p_j)
  = \operatorname{tr}(T_j p_j i_j)
  = \operatorname{tr}(T_j).
$$

Linearity now gives the trace of the sum. The product and the individual spaces may lie in different universes, and the spaces themselves can be infinite-dimensional.

`scalarAction` constructs an `OccurrenceAction` with $D_j=1_{Z_j}$ whenever the prescribed value is $\sum_j w_j\operatorname{tr}(A_j(f))$. On the product, $\sum_j i_j p_j=1$. Let $R$ multiply coordinate $j$ by $w_j$ and let $A(f)$ act there by $A_j(f)$. Then $p_j R i_j=w_j 1_{Z_j}$ and $A(f)i_j=i_j A_j(f)$. Applying `finiteRankPi` to $w_j A_j(f)$ realizes $R A(f)$ as a finite-rank operator with the prescribed trace.

## The connected packet value

For a parameter $P$ in the table and a packet $\pi$ at $P$, `ECR.Spectrum.connectedValue` evaluates `ECR.Spectrum.distribution` at $s=0$ on the full test `f.val` obtained by zero extension. Write $q$ for the component quotient map and $d$ for the factor's `ECR.Kind.index`. Distributing $d^{-1}$ across the sum gives

$$
\sum_{j\in\pi.\mathrm{Occ}}
  \bigl(d^{-1}\,\pi.\mathrm{pairing}_j(q(0+P.s_{\mathrm{Arthur}}))\bigr)
  \operatorname{tr}(A_j(f)).
$$

Indeed, `Classification.Points.spectrum` uses `LocalGroup.theta`, and `Character.distribution` is by definition the trace of `Character.finiteRankIntegratedAction`. Thus $A_j(f)$ uses the chosen representative of the label at $j$, the factor's Haar measure and `f.val`. These are exactly the actions and weights in `TablePlace.FactorModel`, so `scalarAction` applies. The calculation applies to either ordered factor independently.
