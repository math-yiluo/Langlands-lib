# Smooth twisted trace at singular and regular unitary parameters

`ContinuedTraceStatement` gives a criterion for the operator and trace in
Waldspurger, *La formule des traces locale tordue*, §§2.7 and 5.4, used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, pp. 468–470. The correction by opposite factors follows Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*,
§2, Proposition 2.3.

## Representation and chamber data

Take the normalized induction $\pi$ from a unitary admissible representation
of finite length on the zero Levi of a parabolic pair of a real reductive
$G$. Its split exponent is arbitrary. For a twisted action $\tau$ on this
space use the chart $g\mapsto g\delta$ for the given twisted point $\delta$,
with the chosen left Haar measure $\mu$ on $G$. Write
\[
 U(f)v=\int_G f(g)\pi(g)\tau(\delta)v\,d\mu(g).
\]
`HasContinuedTraces` chooses continuous maps $\ell_i$ to the isotypic
blocks $H_i$ extending the algebraic projections on the finite vectors for
the maximal compact subgroup. Write $j_i$ for their inclusions.

Fix a root set $\Phi$, a Levi space $a$, and $A_0\subseteq\Phi$ with all
$v_\alpha=\operatorname{restrictedRoot}(a,\alpha)$ nonzero for
$\alpha\in A_0$. Take `IsOppositePair` factors on $A_0$. In each block take
unitaries $N_{i,S}(x)$ into fixed chamber spaces. Assume `RankOneTransitions`
and real analytic dependence on $x\in a^*$ on each vector. Real parameters
here parametrize the imaginary axis. For $q_\alpha$ the `axisRatio` of the
opposite factors, `canonicalBlock` with identity end maps is
\[
 B_{i,S}(\Lambda)=\prod_{\alpha\in A_0\cap S}
 \frac{q_\alpha(i(x+\Lambda/2)(v_\alpha))}{q_\alpha(ix(v_\alpha))}
 N_{i,S}(x)^{-1}N_{i,S}(x+\Lambda).
\]
The block weight $M_i$ is `continuedWeight`, the regular limit at zero of
$\sum_S B_{i,S}(\Lambda)/\theta_S(\Lambda)$. No regularity restriction is
placed on $x$. The induction exponent and the base point $x$ are separate
arguments, to allow different parameter identifications.

For each smooth vector $u$, `IsMeromorphicShift` assumes chamber vectors
$F_S(\eta)$ weakly meromorphic off locally finite divisors in a complex
parameter space. The model and continuous linear return maps $P_S$ are
fixed for this base point. For each block and chamber require, for all
sufficiently small $\Lambda$ away from the indicated divisors,
\[
 N_{i,S}(x)\ell_i P_S F_S(\eta)=N_{i,S}(x+\Lambda)\ell_i u,
 \qquad \eta=\nu+C(i e\Lambda).
\]
Here $e$ is a real coordinate isomorphism and $C$ a complex coordinate
isomorphism as in `MeromorphicChambersStatement`. The equation only uses
values off the divisors, even when $\nu$ is singular. These hypotheses
leave the construction of the actual intertwining system and its
identification with the compact blocks to applications.

## Value at zero and trace

There are continuous linear maps $A$ to bounded operators and $L$ to scalars
on compactly supported smooth functions with `testTopology`. For $u=U(f)v$
and $w=A(f)v$, `IsWeightValue` gives $\ell_i w=M_i\ell_i u$. It also gives
meromorphic chamber vectors $c_S(t)$ on some regular ray with projections
$B_{i,S}(t\xi)\ell_i u$ as punctured germs. For every such choice of ray
and chamber vectors, $\sum_S c_S(t)/\theta_S(t\xi)$ extends real analytically
to zero with value $w$ and converges in the Hilbert space norm to $w$.

The operator $A(f)$ is trace class, with the unordered sum
\[
 L(f)=\operatorname{Tr} A(f)=\sum_i\operatorname{tr}_{H_i}
   (M_i\ell_i U(f)j_i).
\]
For left compact-finite tests the operator has finite rank. The values on
those tests determine $L$ among continuous linear functionals. This is a
fixed-parameter trace result. It gives no uniform bounds as $x$ varies.
