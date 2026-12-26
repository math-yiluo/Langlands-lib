# Centralizer models from a common diagonal form

This is a derived step in the unit-discriminant orbit calculation of
Halleck-Dubé, Lemma 16.17(1), pp. 155–156. Let $M$ be an integral model
of the affine group $G$ over a nonarchimedean local field $F$. Write $L$
for the inertia fixed field and $U$ for the subgroup of integral points
of $M$ after extension to the integers of $L$.

`RationalLie.UnramifiedCentralizerModel M x` records a representative
$j:H\to G$ of the scheme centralizer of a rational Lie vector $x$ and a
smooth model of $H_L$ with connected fibres. Its integral points must be
exactly the inverse image of $U$ under $j_L$. The integral model is only
required over the integers of $L$.

`unramifiedCentralizerModel_of_conjugate` assumes that $G$ is locally of
finite type and that $k\in U$ carries $x_L$ to $z$. Given a representative
$t:T\to G_L$ for the centralizer of $z$ with the analogous integral model,
the proof chooses the closed representative of the centralizer of $x$.
Base change followed by conjugation gives another representative of the
centralizer of $z$. Uniqueness gives an isomorphism $e:H_L\simeq T$ with
$t\circ e=\operatorname{Int}(k)\circ j_L$. The proof changes the generic
identification of the supplied model by $e^{-1}$. This preserves the integral
group scheme. Conjugation by $k$ preserves $U$, which proves the required
equality of integral subgroups.

`integral_transporter_of_common_target` applies this construction when
$k,l\in U$ carry $x_L,y_L$ respectively to $z$. It applies
`descend_integral_transporter` to $l^{-1}k$ and obtains an element of
$M(\mathcal O_F)$ carrying $x$ to $y$. The existence of the two integral
diagonalizers and the model for the target centralizer are hypotheses here.
