# Descent of the weighted character along an induced orbit

For one fixed ambient test, this statement passes from the scalar
chamber family to the descent identity of Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §5.4(iv), p. 126. It
then extracts the Fourier series and transversality data used in §6.4,
pp. 134–135. The first step is the application of §5.3 (10) indicated
immediately after §5.4(iv).

## Chambers and normalizations

Write $\tilde L\subset\tilde M\subset\tilde G$ for the order of induction
in §6.4. Take a root set $R$ in a finite-dimensional real inner product
space and Levi spaces
$$
 z=\mathfrak a_{\tilde G}=\texttt{centralSpace}\ R,\qquad
 b=\mathfrak a_{\tilde M}\subset a=\mathfrak a_{\tilde L}.
$$
`leviSpaces R a` indexes the intermediate spaces
$L=\mathfrak a_{\tilde M'}$ for $\tilde M'\supset\tilde L$. The factor
`dDescent b (centralSpace R) a L` is the absolute Euclidean Jacobian
of addition
$$
 (a\cap b^\perp)\oplus(a\cap L^\perp)\longrightarrow a\cap z^\perp,
$$
taken as zero if addition fails to be an isomorphism. This is
$d^{\tilde G}_{\tilde L}(\tilde M,\tilde M')$ in §5.3 (7), p. 124.
We write $d_L$ for its complex image. The parabolic for a contributing
$L$ is selected by `descentSection` for a generic offset $\xi\in
a\cap b^\perp$. In these coordinates its chamber contains the point
of $L\cap z^\perp$ congruent to $\xi$ modulo $b\cap z^\perp$. With
the convention $H=H_1-H_2$ on p. 125, this corresponds to taking
$\xi$ to be the projection of $-H$ onto $a\cap b^\perp$ for the second
parabolic.

Let $F$ be an `InducedOrbit` with lattice $\Gamma$ and height projection
$q=$ `F.q`. Write $u(\nu)=$ `F.induce ν`. The scalar functions in the
application are
$$
 J(u(\nu))=J^{\tilde G}_{\tilde M}
   (\operatorname{Ind}^{\tilde M}_{\tilde Q}\tilde\pi_{\tau,\nu},f),
 \qquad
 K_L(\nu)=J^{\tilde M'}_{\tilde L}(\tilde\pi_{\tau,\nu},f_{\tilde P'}).
$$
Here $f_{\tilde P'}$ is the normalized constant term of §5.4, p. 125.
The functions are inputs. The statement assumes continuity on the
imaginary torus of $\Gamma$ and the following identifications on a dense
set $S$ of parameters. For each $\nu\in S$, `ChamberValues` provides
a smooth scalar family germ $c$ on $a$ whose induced family on $b$ has
weight $J(u(\nu))$. Its face weight in the selected parabolic for
every $L$ with $d_L\ne 0$ is $K_L(\nu)$. All these values use the
same $c$ at that parameter. This hypothesis isolates the trace
identifications under induction in stages and passage to constant terms.

## Conclusions

`DescentStatement` first asserts, for **all** $\nu$,
$$
 J(u(\nu))=\sum_L d_L K_L(\nu).
$$
Indeed `LeviWeightsStatement` gives the limit of the induced chamber sum
as the weighted sum of the face values. Uniqueness of the limit through
the regular locus and then continuity give the formula.

For the remaining assertions take additive probability Haar measure
$\sigma$ on the torus of $\Gamma$ and set
$$
 c_L(y)=\int K_L(\nu)e_{-y}(\nu)\,d\sigma(\nu).
$$
`HeightProjections` assumes an additive embedding $Y$ of $\Gamma$
into the ambient real space with image in $a$, and a second height
projection $q'_L$ for each $L$. It requires $Y(\ker q)\subset b^\perp$
and $Y(\ker q'_L)\subset L^\perp$. Assume `TorusSmooth` for each $K_L$
and finite $q'_L$-image of the support of $c_L$ when $d_L\ne 0$.
The support condition is the projected support in §6.4 (6).

The statement gives injectivity of $(q,q'_L)$ for each contributing
$L$, rapid decrease and absolute summability of all $c_L$, and
$$
 J(u(\nu))=\sum_L d_L\sum_{y\in\Gamma}c_L(y)e_y(\nu).
$$
It also gives `Nonempty (F.DescentSeries J)` for use in
`PaleyWienerRealizationStatement`. A common kernel vector maps into
both relative summands of the Jacobian above, whose intersection is
zero when $d_L\ne0$. The Fourier assertions use `Schwartz.FourierSeriesStatement`
on the full lattice of $F$. A finite enumeration of the Levi spaces gives
the series data. This file states the implication and does not establish
the common chamber identifications, smoothness or support assumptions
for particular inducing representations.
