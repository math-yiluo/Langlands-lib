# Joint selection for asymptotically commuting symmetric operators

`Langlands.Analysis.RayleighSystem` consists of a linear map $J$ from a
common real domain to a real inner product space and operators $T_i(n)$ on
the domain, symmetric for the pairing induced by $J$. Neither boundedness of
the operators nor completeness of the domain is required. This formulation
allows a dense domain with estimates taken in the ambient space.

`RayleighSystem.Stable.select_joint` starts with a nontrivial filter on
pairs $(n,v)$ along which $\|Jv\|^2\to1$. It assumes a finite index type and
the following conditions.

* `Stable` means that on any finer filter the change
  $v\mapsto r(v+sT_jv)$ tends to the original filter whenever the new
  vectors have squared norm tending to one. Here $r,s$ are real constants
  and $n$ stays fixed under the change.
* `IterateBounds` requires eventual bounds by two for the norms after
  applying $J$ to $T_jv$, $T_j^2v$ and $T_j^2T_iv$ for each $i,j$.
* `CommutesInLimit` means $J[T_i,T_j]v\to0$ for each pair.

The conclusion gives real $a_i$ and a single nontrivial finer filter along
which every defect $J(T_iv-a_iv)$ tends to zero.

The proof derives the result from `exists_rayleighMoment_refinement`.
For one index $i$, take the first three moments of $T_i$ using the pairing
induced by $J$. They are eventually bounded by Cauchy–Schwarz. If their
limits on a refinement are $a,b,c$, rescale $v+sT_iv$ by the reciprocal
square root of $1+2sa+s^2b$ when this is positive. Expansion and symmetry
give asymptotic unit length and first moment tending to the perturbed
quotient. Stability makes this a cluster value. The scalar lemma then
selects a refinement with limiting second moment equal to the square of
the limiting first moment. Expanding the norm of the defect proves
`Stable.select`.

To iterate, intersect the filter with the condition that this defect tends
to zero. The selected refinement witnesses nontriviality. For
$u=T_iv-a_iv$, symmetry gives
$\|JT_ju\|^2\leq\|Ju\|\,\|JT_j^2u\|$. The last factor stays bounded by
the iterate estimates. Thus `tendsto_op_zero` lets the error pass through
$T_j$. Commuting $T_i$ past $T_j$ adds a vanishing term, which proves
stability of the intersection. Finite induction completes the selection.
