# Height characters in the compact picture

`InductionShiftStatement` gives the representation-theoretic step in
spectral translation for the height coefficients of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, V.1.2, pp. 468–471.
This is a derived result. The shift acts first on sections, then on smooth
tests, and finally on the trace with a common weight.

Fix a real reductive group, a parabolic pair `P`, a Hilbert representation
`σ` of the zero Levi and two inducing parameters `ν, η`. Let `H` be an
additive height into a real normed space `B`, zero on `R.zeroGroup`.
For a continuous real covector `ξ` on `B` put $a(x)=\exp(i\xi(H(x)))$.
Suppose on the split component that
\[
  \eta(t)=\nu(t)+i\xi(H(\exp_P t)).
\]
Write $\pi,\rho$ for the normalized inductions at $\nu,\eta$ respectively.
The isometric identification $e$ induced by equality of the two compact
picture subspaces satisfies $\rho(x)e=a(x)e\pi(x)$. The sign comes from
extending a compact section at $x^{-1}k$ by the inverse inducing factor.

Let $\theta$ be a continuous automorphism with $\theta^{-1}K\subseteq K$.
Suppose bounded operators $T,S$ at the two parameters satisfy
`TransformsSections` for the same multiplicative character $\chi$ and
bounded coefficient operator $U$. Thus the transformed extended section
at $\theta x$ is $\chi(x)^{-1}U$ applied to the original section at $x$.
Then $eT=Se$. Given a Borel Haar measure and smooth compact tests related
by $g(x)=c\,a(x)f(x)$, set $A=\pi(g)T$ and $F=\rho(f)S$, using integration
against that measure. Then $eA=cFe$. The arbitrary complex scalar $c$
allows a change of origin in the height on a twisted space.

For any complex linear weight $W$ on a submodule $D$ of the second space,
suppose $F$ takes values in $D$ and $WF$ is represented by a bounded
trace-class operator $Z$. Then $eA$ takes values in $D$ and there is a
bounded trace-class $Y$ with
\[
  WeA=eY,\qquad \operatorname{tr}Y=c\operatorname{tr}Z.
\]
In applications one must identify the two spectral weights under $e$
and supply trace class at the shifted parameter. The proposition places
no continuity condition on $W$ and permits $c=0$.
