# Proof of the pinning correction formula

`pinningCorrection` proves `PinningCorrectionStatement`. The simple root
coordinates are those of Kaletha, *Covers of reductive groups and
functoriality*, Lemma 3.1.2 and the calculation preceding (3.1.3).

First, `simpleValues_surjective` extends arbitrary prescribed simple root
values to the dual torus. The map from the free abelian group on the
simple indices to $Y$ sending each generator to its coroot is injective
by linear independence. The values define a character of that free
group. Apply `Langlands.Topology.exists_complex_character_extension` to
this injection and character, and evaluate the resulting equality of
characters on each generator. This argument allows the span of the
simple coroots to have torsion in its quotient.

Choose a sign $\epsilon_{\sigma,i}$ as in the hypothesis for each pair
of indices. Evaluating at parameter $1$ and using injectivity of $U_i$
gives uniqueness. Apply surjectivity at each $\sigma$ to obtain a lift.
Conjugating the desired identity for $j(x_\sigma)^{-1}m_\sigma$ by
$j(x_\sigma)$ reduces the comparison to two parameters of $U_i$,
namely $\epsilon_{\sigma,i}r$ and $x_\sigma(\alpha_i^\vee)r$.
They coincide for all $r$ exactly when the scalar factors agree.

For the boundary, conjugate the root element at parameter $1$ and
index $\pi(\sigma\tau)^{-1}i$ by $m_\sigma m_\tau$. Acting successively
gives the parameter
$\epsilon_{\sigma,i}\epsilon_{\tau,\pi(\sigma)^{-1}i}$. Acting by
$j(z)m_{\sigma\tau}$ gives $z(\alpha_i^\vee)\epsilon_{\sigma\tau,i}$.
Injectivity equates the parameters. Finally, for the rescaled root
homomorphisms the source contributes $d_{\pi(\sigma)^{-1}i}$ and the
target contributes $d_i^{-1}$. Each sign equals its inverse, giving
the factor $d_i d_{\pi(\sigma)^{-1}i}^{-1}$ and preserving the square-one
condition.
