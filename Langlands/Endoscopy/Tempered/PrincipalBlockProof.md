# Descent of the principal GL extension to a quotient

`Langlands.Endoscopy.Tempered.principalBlock` proves
[`PrincipalBlockStatement`](PrincipalBlockStatement.md) in all twelve of its
universes. Write $\rho$ for the representation of the principal chart
`(D.gl x).glGroup.model (D.gl x).rep`, $X$ for its extension operator
`(D.gl x).extension`, $\tau$ for the twist `(D.gl x).twist` and $\theta$ for
`glTwist σ n hσ`. The hypotheses give $X\rho(z)=\rho(\tau z)X$, the equivalence
$e_\pi:\pi\to\rho\circ\alpha$, and $\alpha(\theta h)=\tau(\alpha h)$.

## The degree bound

Since $n$ is a block of the proper Levi $M$, the second component of
`Classification.standardDescent` gives $n<\deg G$. With $\deg x.G=n$ this is
`Index.Smaller x.G G`, so the hypothesis on smaller tempered keys gives ECR1
at $x$ itself: for every matched pair $(\varphi,h)$,
$\Theta^{\mathrm{tw}}_{\rho,X}(\varphi)$ equals the connected value of $h$.

## The extension on $\pi$

Put $A=e_\pi^{-1}\circ X\circ e_\pi$. For $h$ in $\mathrm{GL}_n(E)$ and $v$ in $V$,

$$A\,\pi(h)v=e_\pi^{-1}X\rho(\alpha h)e_\pi v
=e_\pi^{-1}\rho(\tau\alpha h)Xe_\pi v
=e_\pi^{-1}\rho(\alpha\theta h)Xe_\pi v=\pi(\theta h)Av,$$

using the intertwining of $e_\pi$, that of $X$, the compatibility of $\alpha$
with the twists, and the intertwining of $e_\pi^{-1}$. Hence `Representation.Equiv.mk`
makes $A$ an `Extension θ π`. The quotient diagram
$X e_\pi(qy)=e_\pi(q\,T.\mathrm{op}\,y)$ gives $A(qy)=q(T.\mathrm{op}\,y)$
after applying $e_\pi^{-1}$.

## The Whittaker normalization

Let $\ell$ be a $(U,\chi)$-equivariant functional on $\pi$. Since $q$
intertwines $I$ with $\pi$, the composite $\ell\circ q$ is a
$(U,\chi)$-equivariant functional on $I$. The hypothesis that $\Omega$ spans
these functionals gives $c$ with $\ell(qz)=c\,\Omega(z)$ for all $z$. The
normalization `T.normalized`, $\Omega(T.\mathrm{op}\,y)=\Omega(y)$, then gives

$$\ell(A(qy))=\ell(q\,T.\mathrm{op}\,y)=c\,\Omega(T.\mathrm{op}\,y)=c\,\Omega(y)=\ell(qy).$$

Every vector of $\pi$ is some $qy$ because $q$ is surjective, so
$\ell\circ A=\ell$. Nothing here needs $\ell$ or $c$ to be nonzero.

## The trace identity

Unfold `PrincipalMatch D x α f z` into scalars $c_j$, tests $\varphi_j$ on the
chart and connected tests $h_j$ with $\varphi_j$ matching $h_j$ for the
principal embedding, the pullback of $f$ along $\alpha^{-1}$ equal to
$\sum_j c_j\varphi_j$, and $\sum_j c_j\,\mathrm{value}(h_j)=z$. The
distribution is moved to the chart in three steps.

1. `BaseChange.twistedDistribution_eq_of_equivalent` for $e_\pi$ replaces
   $(\pi,A)$ by $(\rho\circ\alpha, e_\pi A e_\pi^{-1})$, and
   $e_\pi A e_\pi^{-1}=X$. The admissibility of $\rho\circ\alpha$ comes from
   `isAdmissible_comp_continuousMulEquiv` and that of $\rho$ from the label
   `(D.gl x).rep`.
2. `BaseChange.twistedDistribution_comp_equiv` for $\alpha$ turns
   $\Theta^{\mathrm{tw}}_{\mu,\rho\circ\alpha,X}(f)$ into
   $\Theta^{\mathrm{tw}}_{\alpha_*\mu,\rho,X}$ of the pullback of $f$ along
   $\alpha^{-1}$.
3. The hypothesis $\alpha_*\mu$ = `(D.gl x).glGroup.haar` replaces the measure. A
   private lemma `twistedDistribution_congr_measure` records that equal measures
   give equal twisted distributions; the measure-class instances are
   propositions, so substitution suffices.

The twisted distribution is linear in the test, so the result is
$\sum_j c_j\,\Theta^{\mathrm{tw}}_{\rho,X}(\varphi_j)$. ECR1 at $x$ replaces
each term by $c_j\,\mathrm{value}(h_j)$, and the sum is $z$.

## Scope

The theorem takes the principal datum, its quotient diagram and the matches as
given, exactly as the statement does; it constructs none of them. The sources
of the statement are listed on its page: AGIKMS, arXiv:2410.13504v3, §1.4,
the definition of ECR1 and the GL calculation used in §D.2.
