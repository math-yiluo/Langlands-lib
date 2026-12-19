# Evaluation of the quadratic Tate factor

`Langlands.LocalFactor.PadicAbelian.quadraticEpsilon` proves
`QuadraticEpsilonStatement`, the formula on p. 190 of AGIKMS, *Local
intertwining relations and co-tempered A-packets*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5.
The proof compares the phase of a stable integral with Tate's explicit
conductor formulas.

Write $n$ for the additive conductor, $m$ for the multiplicative conductor,
$q$ for the residue cardinality and $\pi$ for the chosen uniformizer. The
character $\chi$ has values in $\{1,-1\}$. Self-duality gives
$\mu(\mathcal O)=q^{-n/2}$ by `Global.Hecke.selfDualHaar_integerRing`.
Thus `norm_epsilonAt_half` gives $|\epsilon(1/2)|=1$. The spectral shift
`epsilonAt_eq_half_mul` gives $\epsilon(0)=q^{(n+m)/2}\epsilon(1/2)$.
In particular both expressions have the same phase.

For a square parameter, $\chi$ is trivial. The unramified formula at zero
is positive, so the central value is one. The Weil index is unchanged by
scaling by a square, so the quotient is also one.

For a nonsquare parameter, the integrand at zero is
$\chi(x)^{-1}\psi(x)=(a,x)_F\psi(x)$ off the origin. It is continuous there
and measurable everywhere. The theorem `Theta.quadraticGauss` computes the
phase of its integral on large valuation balls as $\gamma(\psi)/\gamma(a\psi)$.
The proof identifies the lattice $\pi^{-(n+j)}\mathcal O$ with such a ball
by choosing $j\geq\max(1,m)$ large enough to contain the threshold element.
At the required zeta argument $1$ the convergence test reduces to $q^{-1}<1$.

* For $m>0$, `setIntegral_additiveLattice_gauss_ramified` evaluates the
  integral as $\epsilon(0)$.
* For $m=0$, nontriviality forces $\chi(\pi)=-1$. Put
  $A=(-1)^n q^n\mu(\mathcal O)=\epsilon(0)$. The integral on the lattice at
  level $n$ is $A(1-q^{-1})/(1+q^{-1})$ by the lattice zeta formula and the
  volume of $\mathcal O^\times$. The additional shell at level $n+1$
  contributes $A$, and subsequent shells contribute zero. Thus the integral
  on the large lattice is $2A/(1+q^{-1})$.

Both computations give a positive real multiple of the central value. The
Weil quotient and the central value have norm one, hence the comparison of
positive multiples gives equality with the specified sign.
