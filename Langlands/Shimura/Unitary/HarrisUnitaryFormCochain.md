# Invariant forms on the negative-line ball as relative Lie cochains

Let \(\Delta\) be a subgroup of the norm-one group \(G\), let \(\rho\) be a representation of
\(G\) on a finite-dimensional complex space \(W\), and let \(e:W\simeq F\) identify \(W\) with
a normed space. `harrisInvariantForms Δ ρ e q` is the space of ambient functions \(\alpha\)
from the coordinate space to \(F\)-valued real alternating \(q\)-forms whose restriction to the
negative-line ball is smooth and satisfies
\(\rho(\delta)e^{-1}\alpha(z)(w)=e^{-1}\alpha(\delta z)(D\delta(z)w)\) for \(\delta\in\Delta\)
and \(z\) in the ball. Values outside the ball are unrestricted in this space. The restrictions
to the ball are the \(\Delta\)-invariant forms of Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.1.5, printed
p. 139. The cohomology comparison in
`Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison` uses the zero extensions:
the forms in `smoothSections` (from `Langlands.Analysis.SmoothSectionAcyclicity`), which are
smooth on the ball and zero outside it. The cochain of a form below evaluates it only at orbit
points \(g\cdot0\), which lie in the ball, so it depends only on the restriction to the ball.

## From forms to cochains

The orbit pullback `harrisOrbitPullback` pulls a form back along the orbit map of
`Langlands.Shimura.Unitary.HarrisUnitaryBallFrame`. The frame pullback `harrisFramePullback`
also evaluates it on left translates, so that at a group point \(g\) and a tuple \(y\) of
ambient tangents it is \(\alpha(g\cdot0)(\operatorname{frame}(g)y)\). On the open set
`harrisOrbitBallDomain` of ambient tuples whose orbit lies in the ball, the frame pullback of a
smooth form is smooth (`contDiffOn_harrisFramePullback`). The local instance
`harrisMatrixTupleNormTopology` makes instance search use the operator-norm topology on matrix
tuples. It agrees definitionally with the product topology.

For a tuple \(y\) in the real Lie model, `harrisFrameCochainReal` sends \(y\) to the
\(F\)-valued function \(g\mapsto\alpha(g\cdot0)(\operatorname{frame}(g)y)\) on the group; it is
real alternating in \(y\) (`harrisFrameCochainReal_apply`). `harrisFrameCochain` extends this
map complex-multilinearly from the real form `harrisUnitaryLieRealForm` to the complexified Lie
algebra, with `alternatingExtend` from `Langlands.LinearAlgebra.RealFormMultilinearExtension`,
and then applies \(e^{-1}\) pointwise, so that its values are \(W\)-valued functions on the
group. On a real tuple its value is \(u(g)=e^{-1}\alpha(g\cdot0)(\operatorname{frame}(g)y)\)
(`harrisFrameCochain_apply_incl`). For an invariant form these \(W\)-valued functions satisfy
\(u(\delta g)=\rho(\delta)u(g)\) for \(\delta\in\Delta\) by `harrisBallFrame_mul` and the
invariance of \(\alpha\). They are smooth in the exponential charts by
`contDiff_harrisUnitaryMatrix_exp_mul` and the smoothness of the frame pullback. So they lie in
the smooth induced module `harrisUnitarySmoothInduced` (`harrisFrameCochain_incl_mem`,
`harrisFrameCochain_mem`).
`harrisFormCochain` composes the resulting alternating map `harrisFrameCochainInduced` with the
inverse of the tensor realization `harrisUnitarySmoothInductionEquiv`. This gives an
alternating map on `HarrisUnitaryLieAlgebra` with values in
\(C^\infty(\Delta\backslash G)\otimes W\). The induced function of its value on real tangents
is the frame cochain (`harrisUnitaryTensorToInduced_harrisFormCochain_incl`), and tensors are
determined by their induced functions (`harrisUnitaryTensorToInduced_ext`).

## Relative cochain properties

`harrisFormCochain_eq_zero_of_mem`: the cochain vanishes when one argument lies in the compact
Lie algebra. By `multilinear_eq_zero` it suffices that the real and imaginary parts of such an
argument commute with the signature matrix (`harrisUnitaryLieRealForm_re_commute`,
`harrisUnitaryLieRealForm_im_commute`) and that the frame kills such model tangents
(`harrisBallFrame_eq_zero`).

`harrisFormCochain_ad`: for \(k\) in the compact subgroup, the cochain evaluated on
\(\operatorname{Ad}(k)x\) is the image of its value under the tensor product of right
translation and \(\rho(k)\). By uniqueness of the alternating extension it suffices to check
real tuples. There the orbit map is invariant under right multiplication by \(k\)
(`harrisOrbitMap_mul_compact`), and the frame at \(gk\) is the frame at \(g\) composed with
conjugation by \(k\) (`harrisBallFrame_mul_compact`).

## Comparison with Borel–Wallach

In Borel–Wallach VII.2.4, printed p. 141, a \(\Delta\)-invariant form on \(G\), evaluated on
left-invariant vector fields, becomes a function with \(\omega(\delta g,y)=\rho(\delta)\omega(g,y)\);
the frame cochain values above are such functions. Untwisting by
\(\omega^0(g)=\rho(g)^{-1}\omega(g)\) (VII.2.3 (2)–(3), VII.2.4 (6) and VII.2.7, printed
pp. 140–142) passes to \(C^\infty(\Delta\backslash G)\otimes W\). In VII.2.7 (1), printed
p. 142, the image of the \(\Delta\)-invariant forms on \(G/K\) among all forms on \(G\) under
\(\omega\mapsto\omega^0\) consists of the forms \(\eta\) satisfying three conditions:
\(l_\delta\circ\eta=\eta\) for \(\delta\in\Delta\), \(r_k\circ\eta=\rho(k)^{-1}\eta\) for
\(k\in K\), and \(i_x\eta=0\) for \(x\in\mathfrak k\).

Here the first condition is carried by the coefficients. The inverse of the tensor realization
`harrisUnitarySmoothInductionEquiv` untwists a function \(u\) of the smooth induced module to
\(g\mapsto\rho(g)^{-1}u(g)\). Because \(u(\delta g)=\rho(\delta)u(g)\), this function is left
\(\Delta\)-invariant, so its coordinates descend to smooth functions on \(\Delta\backslash G\)
(`Langlands.Shimura.Unitary.HarrisUnitarySmoothInduction`). Thus the untwisted cochain already
satisfies \(l_\delta\circ\eta=\eta\). On such left \(\Delta\)-invariant untwisted forms,
`harrisFormCochain_eq_zero_of_mem` and `harrisFormCochain_ad` correspond to the two remaining
conditions, \(i_x\eta=0\) for \(x\in\mathfrak k\) and \(r_k\circ\eta=\rho(k)^{-1}\eta\) for
\(k\in K\). In Borel–Wallach the second condition is stated for forms on \(G\). Here it is stated
for the cochain, as equivariance for the adjoint action of \(K\) on the Lie algebra and the
tensor product action on \(C^\infty(\Delta\backslash G)\otimes W\). Membership in the Library's
relative cochains also requires equivariance for the compact Lie algebra. For the zero
extensions used in the comparison this is proved in
`Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison` with the Cartan criterion.
The retained source is `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
