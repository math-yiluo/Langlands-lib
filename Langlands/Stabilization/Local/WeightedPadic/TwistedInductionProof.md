# Proof of twisted induction in one compact picture

`twistedInduction` proves [`TwistedInductionStatement`](TwistedInduction.md).
Write \(\alpha,\beta\) for the automorphisms of \(G,M\) on rational points,
\(i\) for the Levi inclusion, \(j(m)=i(m)z\) for the twisted embedding,
and \(r\) for `L.L.chart.root`. The inducing representation is \((\pi,A)\).
The construction realizes Waldspurger's induction formula in *La formule
des traces locale tordue*, arXiv:1205.1100v2, §2.5 (3), p. 37, with the
choice of origin for imaginary twists in §2.6, p. 38.

## Restriction and change of parameter

The identity \(z\alpha(u)=\operatorname{ad}_{j(1)}(u)z\) converts the
chart's closed embedding \((m,u)\mapsto j(m)\alpha(u)\) into the ordinary
closed embedding \((m,u)\mapsto i(m)u\). Its image times \(K\) is closed.
The Iwasawa pushforward assigns measure zero to the complement, so positivity
of Haar measure on nonempty open sets gives \(G=i(M)UK\) (`decompose`).
The automorphisms of \(U\) at \(j(m)\) and \(j(1)\) also allow moving a
radical element past \(i(m)\) (`commuteU`).

For \(i(m)u\in K\), every nonnegative power has the form \(i(m^n)u_n\in K\).
The inverse image of \(K\) under the ordinary closed embedding is compact.
The locally constant Levi height takes only finitely many values there, so
the multiples \(nH_M(m)\) lie in a finite set. The height image is a subgroup
of a real vector space and this forces \(H_M(m)=0\). The same argument on
\(K\) gives \(H_G(K)=0\).

Two decompositions of one point have Levi factors whose quotient can be
multiplied by a radical element to lie in \(K\). Thus `parHeight` satisfies
\[
 h(i(m)uk)=e(H_M(m)),\qquad h(i(m)ux)=e(H_M(m))+h(x).
\]
For any subset of the height group, the complement of its inverse image
is the ordinary product image of a closed subset of \(M\times U\), multiplied
on the right by \(K\). This proves local constancy. Multiplying a section
at \(s\) by \(\operatorname{phase}(h(x),t-s)\) shifts it to \(t\) and preserves
its restriction to \(K\). Ordinary covariance and the decomposition show
that restriction is injective (`extK`). Shifting back is therefore inverse,
and every family preserving restriction must be this one with source
parameter zero (`picture_unique`, `picture_eval`).

## Admissibility

Transport right translation through \(R_s\). For a section \(f\), the open
set of pairs with \(f(xg)=f(x)\) contains \(K\times\{1\}\). The tube lemma
and van Dantzig's theorem give an open subgroup fixing all values on \(K\)
under right translation. Injectivity of restriction gives smoothness.

For any open subgroup \(J\) choose finitely many translates \(xJ\) covering
\(K\). For each such \(x\), choose an open subgroup \(H_x\) of \(M\) on which
`inducingFactor` equals one and \(x^{-1}i(H_x)x\subset J\). Both conditions
hold in an identity neighborhood by local constancy and continuity. For a
\(J\)-fixed section the value at \(x\) lies in \(\pi^{H_x}\) by ordinary
covariance. These evaluations inject the fixed space into the finite product
of the \(\pi^{H_x}\), finite-dimensional by `τ.admissible`.

## The origin and its covariance

Twisted conjugation of \(m\) by \(m\) gives \(\beta(m)\). The induced
radical automorphisms are conjugate by `ParabolicChart.exists_adU_intertwiner`.
The Haar scales agree by `ParabolicChart.conjugate_scale` and `scale_unique`,
so positivity gives \(r(\beta(m))=r(m)\). `Weighted.twistedHeight_auto`
then gives invariance of the entire inducing factor.

Define the homeomorphism \(q(x)=z\alpha(x)\) and the linear equivalence
\(D_x=\omega(x)r(1)A\). The map \(q\) carries the action of \(i(m)u\) to
that of \(i(\beta(m))\operatorname{ad}_{j(1)}(u)\). The intertwining law
of \(A\), character restriction to \(M\), and triviality on \(U\) give
\[
 D_{i(m)ux}\big(c_s(m)\pi(m)v\big)=c_s(\beta(m))\pi(\beta(m))D_x v,
 \qquad c_s(m)=\frac{r(m)}{r(1)}\operatorname{phase}(e(H_M(m)),s).
\]
Consequently \(g(q(x))=D_x f(x)\) identifies sections in both directions
(`transport`). Local constancy follows in each direction from local
constancy of the character and continuity of the coordinate change.
This defines a bijection, which transports by \(R_s\) to the origin \(B_s\).

For \(xd=j(m)\alpha(y)=i(m)q(y)\), evaluate the translated section by
ordinary covariance at \(q(y)\). The \(r(1)\) of \(D_y\) cancels the
denominator of \(c_s(m)\), giving the required formula for every decomposition.
Right translation determines \(\rho_s\), and the formula at \(d=m=1\)
determines \(B_s\) since \(q\) is onto. The identity
\(q(xg)=q(x)\alpha(g)\) yields
\(\rho_s(\alpha(g))B_s=\omega(g)B_s\rho_s(g)\).
The restriction of \(\rho_s\) to \(K\) is independent of \(s\) since
right multiplication by elements of \(K\) preserves \(K\).

## Finite frequencies and ambient twists

For \(k\in K\) and \(x=q^{-1}(kd)\), `twisted_eval` gives
\[
 (\rho_s(d) B_s f)(k)=\operatorname{phase}(h(x),s) D_x f(x).
\]
For \(d\) in a compact set \(C\), the set \(q^{-1}(KC)\) is compact,
so its image under \(h\) is finite. `slice` keeps \(D_x f(x)\) exactly
where \(h(x)=y\) and assigns zero elsewhere. Summing the slices with their
phases gives the restricted operator. Choose a linear left inverse to
restriction into all functions on \(K\) by `LinearMap.exists_leftInverse_of_injective`.
Applying it to the sum gives the desired endomorphism coefficients. Individual
slices need no separate extension theorem for sections.

Finally `Weighted.leviHeightLinear_point`, `Weighted.twistedHeight_radical`
and vanishing of the ambient height on \(K\) give
\(\operatorname{projectLinear}(h(x))=g(H_G(x))\), where \(g\) now denotes
the ambient lattice coordinates. By `DualProjection` a shift by `pull t`
inserts the phase at this projected height. At \(kd\) the height is \(H_G(d)\),
giving `heightCharacter`. At \(q^{-1}(k)\) it is \(-H_G(z)\) by invariance
under \(\alpha\), giving the phase at `(basedAmbient L g).origin`.
