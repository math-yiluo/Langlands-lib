# Weighted descent under normalized twisted induction

`RationalDescentStatement` is a formulation of Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §5.4 (iv), pp. 125–126,
with the imaginary parameter used in §6.4 (8). This module states the
result. Write $\tilde N\subset\tilde M\subset\tilde G$ in the order of
induction. The given `DescentGeometry` fixes compatible parabolics for the
three spaces and the choices for the intermediate Levi spaces. The field
is nonarchimedean of characteristic zero. Both height lattices are full
in their real spaces and the ambient character is unitary.

## Terms

For every compact smooth test $f$ on the ambient space, `FaceData` exists.
For each Levi flat $Z$ let $\tilde Y_Z$ be the intermediate space of the
chosen face, with outer parabolic $\tilde P_Z$ and unipotent radical $U_Z$.
The test component of the data is compact smooth and has values
$$
 f_{\tilde P_Z}(y)=\delta_{\tilde P_Z}(y)^{1/2}
  \int_{U_Z(F)\times K}\omega(k)f(k^{-1}j_Z(y)u k)\,du\,dk.
$$
This is `ParabolicChart.constant` in the given twisted coordinates. The
outer `SourceRestriction` fixes the product of measures through the
Iwasawa formula for the ambient and intermediate Haar measures. The
family component is a weighted family for $\tilde N$ in $\tilde Y_Z$ in
the sense of `RationalChambers.IsWeightedFamily`. Thus `H.value τ Z ν`
is $J_{\tilde N}^{\tilde Y_Z}(\tau_\nu,f_{\tilde P_Z})$.

Let $\tau$ be a tempered finite-length twisted representation of $\tilde N$.
A normalized action `I` for the inner parabolic exists, realized using
`SameRestriction` and `Induces`. Take any such action. `RealizesInduction` takes a family of
tempered representations $\pi_M(\nu)$ of $\tilde M$ whose ordinary
twisted trace distributions equal those of `I` at all $\nu$. The
integrated action uses the measure on $M(F)$ and the twisted operator
`I.origin ν`. Such a family exists. The condition specifies its traces
and allows any representation with the same traces.

## Formula and origin

For every such choice, every weighted family $J$ for $\tilde M$ in
$\tilde G$, and all test and face data as above, the identity is
$$
 J(\pi_M(\nu),0)(f) =
 \sum_Z d_{\tilde N}^{\tilde G}(\tilde M,\tilde Y_Z)
             J_{\tilde N}^{\tilde Y_Z}(\tau_\nu,f_{\tilde P_Z})
 \qquad\text{for every }\nu.
$$
The zero in the left side means the twist is already in the inducing
representation. `DescentGeometry.factor` is the complex image of
`dDescent`, the absolute Jacobian in §5.3 (7), with zero for a singular
sum. The same generic displacement selects all contributing faces.

The statement also specifies the reduction indicated after §5.4 (iv).
On a dense subset of the inducing torus there is a scalar chamber family
germ for $a=\mathcal A_{\tilde N}$ whose induction to
$b=\mathcal A_{\tilde M}$ has weight the left side. Its relative weights
at the contributing faces are the displayed constant-term values.
The mathematical origin is normalized induction in stages and the
composition of the standard intertwining operators in the §2.7 family.
The scalar germ is obtained by taking the trace against the integrated
test. On a face one performs the outer integration first, giving the
normalized constant term. The common relative metric fixes the
normalization of all the weights. Applying §5.3 (10) gives the sum in
general position. Passage to all parameters requires regularity in the
parameter of $\tilde N$, including for the induced family on the left.
The trace dependence of §2.7 (1)–(3) explains why changing the
representatives in `RealizesInduction` leaves that side unchanged.

For the unitary hypothesis of MW II.1.1 there is also the case where the
character of $\tilde N$ is nontrivial on the fixed center. Then
`CentralVanishingStatement` gives zero for the induced twisted trace in
$\tilde M$ and for all the face families with inducing Levi $\tilde N$.
The zero representation realizes this induced trace. For any other
representative with the same trace, use `VirtualWeightedStatement` if the
character of $\tilde M$ is admissible and central vanishing again otherwise.
The zero germ suffices in this case. If the character of $\tilde N$ is
admissible, so are those of the intermediate and ambient groups by
restriction of central elements.
