# The quadratic integral in orbit coordinates

This is the Gaussian calculation for the Hessians in
`LieKernel.StationaryPhaseStatement`. Let \(y,z\) be commuting regular
elements of the rational Lie algebra \(\mathfrak g\), and let \(B\) be
the invariant pairing of the kernel. Write
\[
  Q=\operatorname{im}(\operatorname{ad}y),\qquad
  V=\mathfrak g/\mathfrak g_y,\qquad
  \pi:\mathfrak g\longrightarrow V.
\]
Let \(q\) be symmetric and nondegenerate on \(V\), with
\(q(\pi v,\pi w)=B([v,z],[y,w])\). The measure \(dQ\) is self-dual for
\(\psi(B|_Q)\). Write \(\alpha\) for the residue-normalized absolute value
and \(\delta(u)=\sqrt{\alpha(D(u))}\) for the discriminant factor.

`StationaryGauss.integral_of_contains_ball` proves the formula
\[
  \int_L \psi\big(aq(\pi w,\pi w)/2\big)\,dQ(w)
  =(\delta(z)\delta(ay))^{-1}
    \gamma\big(v\mapsto\psi(aq(v,v)/2)\big),
\]
where \(\gamma\) denotes the Weil index on \(V\). Given a continuous
function \(N:\mathfrak g\to\mathbb R\) homogeneous for \(\alpha\),
there is a constant \(C>0\) valid for all \(a\ne0\) with \(ay\) regular,
\(r>0\) with \(\alpha(a)r^2\ge C\), and compact open additive subgroups
\(L\) of \(Q\) containing \(\{w\in Q:N(w)\le r\}\). For nonnegative
\(N\) vanishing only at zero and satisfying the strong triangle inequality,
`integral_ball` takes \(L\) equal to this ball by `ball_subgroup`.

The restriction of \(\pi\) to \(Q\) is a linear equivalence by the
Cartan decomposition into kernel and range of \(\operatorname{ad}y\).
The summands are orthogonal for \(B\), so `WeylSplit.nondegenerate_restrict`
gives nondegeneracy on \(Q\). On this complement consider
\[
  T=(\operatorname{ad}z)|_Q\circ(\operatorname{ad}(ay))|_Q .
\]
Both elements have the same Cartan as \(y\) by `StationaryAlgebra.cartan_eq`.
`WeylConcrete.lieDiscriminant_eq_det_adRange` gives injectivity of the two
factors and identifies their determinants. Hence \(T\) is invertible with
\(\det T=D(z)D(ay)\). Skew-adjointness of \(\operatorname{ad}z\) gives
\(a q(\pi v,\pi w)=B(v,Tw)\).

To finish, `integral_equiv` pulls the quadratic form back by a linear
equivalence. Its Weil index is unchanged by `Theta.weilIndex_comp_addEquiv`,
since the equivalence and inverse are continuous. `integral_subgroup` in
`StationaryQuadratic` evaluates the integral for the measure self-dual for
the polarized phase. By `FourierProof.selfDualMeasure_change` this measure
is \(\sqrt{\alpha(\det T)}\,dQ\). Dividing by the positive scalar gives
the formula above.
