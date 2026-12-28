# Regrouping the discrete terms

Arthur, *A stable trace formula III*, Proposition 2.2, uses the discrete
terms at \(t=\|\operatorname{Im}\nu\|\). The comparison in §9, (9.1)
and (9.2), is at each infinitesimal character \(\nu\).

`DiscreteExpansion` labels each summand by its character. The map
`imNorm` represents the norm of the imaginary part. Given a test \(f\),
`FiniteAt` requires only finitely many nonzero summands in each norm
fibre. `regroup` proves
\[
  \sum_{i\,:\,\|\operatorname{Im}\nu_i\|=t} a_i(f)
  =
  \sum_{\nu\,:\,\|\operatorname{Im}\nu\|=t}
       \sum_{i\,:\,\nu_i=\nu} a_i(f).
\]
Indeed, take the finite support at \(t\) and its image under the
character map. A nonzero inner sum on the right must have its character
in this image. Partitioning the finite support by that map gives the
equality. This does not require finite support over all \(t\).

`GeometricTrace.DiscreteData` applies this description to the ordinary,
endoscopic and stable discrete expansions, with a common character space
and possibly different sets of summands. It takes as inputs the support
conditions, the spectral reductions to unordered sums over \(t\), and
the comparisons at \(\nu\). The endoscopic difference uses admissible
tests. The stable reduction and vanishing use admissible stably null
tests for quasi-split groups. The residual trace in the latter reduction
is the invariant trace minus the weighted sum on proper endoscopic data.

`absolute` and `absoluteS` deduce absolute convergence directly from
the reductions, independently of the comparison hypotheses in their
proofs. A `HasSum` over the real index set is unconditional, and a
summable complex family has summable norms. In the endoscopic reduction
this conclusion concerns the difference of the discrete terms.
