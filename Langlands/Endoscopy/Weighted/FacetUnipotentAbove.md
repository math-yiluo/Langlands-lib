# Geometric unipotent actions on the chart filtration

Let \(C\) be a chart over \(F\), let \(K=F^{\mathrm{sep}}\), and take a
cocharacter \(\nu\) of the pinned torus of \(G_K\). Its composite with
the torus inclusion is denoted by \(\phi\). The linear map
`Chart.pairedDegree` assigns to a character \(\chi\) the integer
\[
  \theta(\chi)=\langle C.L.\mathrm{weight}(\chi),\nu\rangle .
\]
Write \(V_{\ge j}\) for `C.above (C.pairedDegree ν) j` from
`OriginCoreIwasawa`. In these coordinates the toral part has degree zero
and the line of a root \(\alpha\) has degree \(\theta(\alpha)\).

For \(u\in U_\phi(K)\), the dynamic unipotent subgroup, and any integer
\(j\), `Chart.adjoint_sub_mem_above` proves
\[
  X\in V_{\ge j}\quad\Longrightarrow\quad
  \operatorname{Ad}(C.\mathrm{atChart}(u))X-X\in V_{\ge j+1}.
\]
The chart map on points is the one defined in `OriginAdjointPolynomial`.
In particular, for a toral vector the difference is supported on roots
of strictly positive degree. This is useful when seeking an upper
triangular representative of a translated filtration in
`FacetTameOrbitTranslate`.

## Proof

`Chart.atChartLie` transports the pinned Lie algebra over \(K\) to the
geometric Lie algebra of the chart by the base change equivalence followed
by the adjoint action of the chart conjugator. The inverse uses the inverse
conjugator. The compatibility of the base change equivalence with the
adjoint action gives `Chart.atChartLie_smul`.

`Chart.atChartLie_mem_above_iff` identifies \(V_{\ge j}\) with the sum
of the \(\phi\)-weight spaces of weights at least \(j\). For the forward
implication, expand the chart vector into its toral and root components.
Restriction of weights to \(\nu\) gives the degrees above, and all
components of degree less than \(j\) vanish. For the converse, consider
a vector of weight \(n\). Project its expansion onto the weight \(n\)
space using the internal direct sum for the split multiplicative group.
The projection fixes the vector, keeps each component of degree \(n\)
and kills the others. Thus the vector has chart degree \(n\). Summing
these inclusions for \(n\ge j\) gives the converse.

Finally, apply the first part of `adjointUnipotentExpansionStatement`
from `AdjointUnipotentExpansionProof` to the identity homomorphism on
the group over \(K\). On each weight \(m\) space the difference from
the identity lands in weights at least \(m+1\). Linearity extends this
to the sum over \(m\ge j\). Transporting the result by `atChartLie`
gives the claimed inclusion.
