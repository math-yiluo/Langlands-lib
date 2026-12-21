# Adjoint law for the normalized maximal reflection

`ReflectionAdjoint.ReflectionAdjointStatement` is a conditional reduction of
Arthur's (2.3.10) and the adjoint equality in Mok's (3.3.8) to data for a
maximal parabolic $D=(P,M,N_P)$. It uses normalized induction, the
representative $w=\mathrm{ls}\cdot\epsilon$ of `titsLift`, and its group
inverse. For $\pi_s=\exp(sa)\pi_0$ write $w\pi_s(m)=\pi_s(w^{-1}mw)$.
The forward family $R(s)$ maps $I_P(\pi_s)$ to $I_P(w\pi_s)$ and the reverse
family $R'(s)$ maps back. For all sufficiently small nonzero purely imaginary
$s$ and **all** sections $f,g$ of the respective source spaces the conclusion is
$$
 \int_K b((e(s)R(s)f)(k),g(k))\,d\nu(k)
 =\int_K b(f(k),(R'(s)g)(k))\,d\nu(k).
$$
This is the `pairing` premise of `MaximalReflectionStatement`, with $b$
conjugate-linear in its first variable. Only the forward family carries $e$.
The representative may include the extra component of a full even orthogonal
group. No connectedness of $G$ is required.

## Inputs for the inducing data

* Supply a second countable locally compact nonarchimedean group with Borel
  measures as in the signature, a parabolic, a lift normalizing $M$, and the
  data of [WeylAdjoint](WeylAdjoint.md), `Geometry`. In particular $K$ is
  compact open with $G=PK$, $\nu$ is Haar on $G$, and the two quotient
  measures come from a common Haar measure on $N_P$. The Levi measure is
  two-sided and invariant under conjugation by $w$. The half moduli are
  reciprocal under this conjugation. See [ArthurRadical](ArthurRadical.md)
  for the separate measure comparison.
* Supply `IsLine` with continuous real additive $a$, smoothness at every
  parameter, and `IsInner b`. A `LeviTensor` identifies $M$ with
  $\mathrm{GL}_k(E)\times H$, identifies the inducing space with
  $X\otimes_{\mathbb C}Y$, and specifies the factorization of $\pi_0$ and
  of $b$ on pure tensors. The ring $E$ is allowed to be split. In the
  application $X$ is the general linear Arthur factor and $Y$ the residual
  classical packet member. `UnitaryGL` requires an invariant inner product
  on $X$. `UnitaryBelow` requires the same for $Y$ under the hypothesis
  $n<N$, with $N$ the ambient standard degree. The Levi relation $2k+n=N$
  and $k>0$ imply this strict decrease. Thus the latter input is the
  lower-degree unitarity hypothesis used in the induction. The degree and
  product identifications are supplied data. Packet membership and the
  two factor unitarity results are external.

## Operators, scalar comparison and continuation

Put $j(s)=-\bar s$. On a nonempty open chamber $A$, `Normalized` specifies
$R(s)=r(s)^{-1}J(s)$ with `Lift.Realizes`. On $j(A)$, `ReverseNormalized`
specifies $R'(t)=r'(t)^{-1}J'(t)$ with `ReverseIntegral` on $w\pi_t$.
Thus the raw integrands use $w^{-1}nx$ and $wnx$ respectively, with scalar
absolute convergence as in [WeylAdjoint](WeylAdjoint.md).

Supply [ArthurAdjoint](ArthurAdjoint.md), `AdjointScalars`, including the
opposite Frobenius and epsilon data, inversion fields, and the two conditions
at zero on the left translations. For $Q=w^{-1}Pw$ the same-Levi comparison
is $\overline{r_{Q|P}(s)}=r_{P|Q}(j(s))$. With $B,C$ the ordered blocks for
$(P,Q),(Q,P)$, the chamber inputs identify $e/r$ with the graded multiplier
of $B$ at $s$, and $1/r'$ with the graded multiplier of $C$ at $-t$ times
the inverse-representative correction $\zeta$. These multipliers include
$\lambda(w)^{-1}$ and $\lambda(w^{-1})^{-1}$ respectively. The resulting
identity
$$
 \overline{e(s)r(s)^{-1}}=r'(j(s))^{-1}
$$
transfers the mixed adjoint identity to the normalized operators.
Identifying these blocks, factors and measures for a given group remains
an input to this specialization.

Finally assume flat extensions of every section on both lines at every
parameter. Require the forward and reverse coefficients on flat sections
to be meromorphic on $S$ and $j(S)$ respectively for connected open $S$
containing $A$ and zero. Both families include `Continued` at zero, so
existing finite punctured limits there give the assigned coefficient values.
Require $e$ meromorphic on $S$, analytic and nonzero at zero. Assume that
on a common punctured imaginary interval all coefficients of both families
are analytic at each point. [AdjointContinuation](AdjointContinuation.md)
explains the role of this last assumption when specializing to $j(s)=s$.

## Sources

* Arthur, *The Endoscopic Classification of Representations* (2013),
  pp. 80–83, Proposition 2.3.1, (2.3.3), (2.3.6)–(2.3.10), pp. 87–88
  for adjunction and continuation, p. 95 for the Weyl representative.
* Mok, arXiv:1206.0882v5, p. 54, Proposition 3.3.1(b), (3.3.8).
* AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25, and Theorem 6.5.1,
  Steps 3–4, pp. 115–117, for the normalization and imaginary-axis application.
