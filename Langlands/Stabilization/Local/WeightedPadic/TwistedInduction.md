# Twisted induction in one compact picture

`TwistedInductionStatement` concerns a `SourceLevi X M` over a
characteristic zero nonarchimedean local field, with `AdmissibleCharacter X`.
Use \(G,M\) for the acting groups of rational points. The parabolic chart
supplies \(i:M\to G\), the unipotent radical \(U\), a compact subgroup
\(K\) and the twisted embedding \(j(m)=i(m)z\) in left coordinates. Write
\(\alpha\) for the twist in the ambient chart. The compatibility of
characters on \(M\) and triviality on \(U\) belong to `SourceRestriction`.

## Ordinary sections

The input \(\tau=(\pi,A)\) is a `TemperedOmega M`. Fix a full lattice
coordinate system \(e\) for the Levi height \(H_M\). Write
\(\chi_s(m)=\operatorname{phase}(e(H_M(m)),s)\). The normalized induced
space `sections L e τ s` consists of locally constant functions on \(G\)
with values in the smooth space of \(\pi\), satisfying
\[
 f(i(m)ux)=\frac{r(m)}{r(1)}\chi_s(m)\,\pi(m) f(x).
\]
Here \(r(m)>0\) is `L.L.chart.root m`. The chart specifies the pushforward
of Haar measure on \(U\) by the action of \(j(m)\) as \(r(m)^{-2}du\).
The action of \(i(m)\) is the action of \(j(m)\) composed with the inverse
action of \(j(1)\). This explains the quotient in `inducingFactor`, the
positive square root of the ordinary modulus times the phase.

`SameRestriction` asks for linear equivalences \(R_s\) from the space at
zero to these spaces that preserve all values on \(K\).
The first conclusion is existence and uniqueness of this family.
The underlying compact picture uses \(G=i(M)UK\). In the supplied
Iwasawa formula the product has full measure, and it is closed by the
closed product embedding and compactness of \(K\). The Levi projection of
\(i(M)U\cap K\) is compact and therefore has zero logarithmic height.
This accounts for the same restriction condition at every parameter.

## The induced operators

The formula is Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §2.5 (3) p. 37 with the twists of §2.6 p. 38.
Write \(\rho_s\) and \(B_s\) for `P.ρ s` and `P.origin s` on the space
at zero. `Induces` requires right translation after applying \(R_s\) and
the identity
\[
 (R_s(\rho_s(d)B_s f))(x)=
 \omega(x')\,r(m)\,\chi_s(m)\,\pi(m)A\big((R_s f)(x')\big)
 \qquad\text{whenever }xd=j(m)\alpha(x').
\]
The last condition is the expression in left coordinates of the
decomposition of \(x\) times the twisted point with coordinate \(d\).
It is imposed for every such decomposition. The twisted modulus here is
\(r(m)\) itself. Taking \(m=1\) gives \(x'=\alpha^{-1}(z^{-1}xd)\).
Ordinary covariance and the intertwining law of \(A\) account for changes
of \(m\).

For every family \(R\) as above, the statement asserts unique existence
of `InducedAction` with these formulas. Its admissibility includes
smoothness and finite-dimensional fixed spaces for open subgroups.
The statement also gives bijectivity of \(B_s\), twisted covariance
\(\rho_s(\alpha(g))B_s=\omega(g)B_s\rho_s(g)\), and independence of
\(\rho_s|_K\) from \(s\).

The twisted operator \(\rho_s(d)B_s\) is a trigonometric polynomial in
\(s\) with coefficients in the algebraic endomorphisms of the space at
zero. A single finite set of frequencies suffices for \(d\) in any given
compact set. Indeed the points \(x'=\alpha^{-1}(z^{-1}xd)\) for \(x\in K\)
then stay in a compact set. Their decompositions \(x'=i(n)uk'\) have
\(n\) in a compact set by the closed product embedding and compactness
of \(K\), so \(e(H_M(n))\) takes only finitely many values. Using \(m=1\)
in the displayed formula and ordinary covariance leaves just these phases
on restriction to \(K\). Coefficients can be recovered by finite linear
combinations of evaluations in \(s\) on the span of the phases, and
restriction to \(K\) detects the resulting operator identity.

## Ambient twists

Let \(g\) identify the ambient height image with a full lattice, and
let \(t\mapsto\iota(t)\) be dual to `projectLinear L e g`. Write \(C\)
for `basedAmbient L g`. The last two assertions give
\[
 \rho_{s+\iota(t)}=\operatorname{heightCharacter}(C.\mathrm{linear},t)
 \otimes \rho_s,\qquad
 B_{s+\iota(t)}=\operatorname{phase}(-g(H_G(z)),t)B_s .
\]
Indeed the change of section away from \(K\) is multiplication by the
ordinary ambient phase since \(H_G(K)=0\). Evaluating the formula with
\(d=m=1\) on \(K\) leaves the phase at the height of
\(\alpha^{-1}(z^{-1}x)\), which is \(-H_G(z)\).
These are the action identities in `AmbientTwists`. The behavior of
the intertwining families there is a separate issue.
