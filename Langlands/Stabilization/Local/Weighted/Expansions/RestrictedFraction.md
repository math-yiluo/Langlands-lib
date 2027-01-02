# Restriction of rational standard intertwiners

`RestrictedFractionStatement` formulates the continuation step in the
restriction of intertwining operators used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.2.6,
pp. 336–337. The comparison by cross multiplication is a consequence
of the defining integrals and uniqueness of finite Laurent expansions.

Use the model pair of parabolics $L,Q$ and the source pair $L_0,Q_0$.
Assume `SectionInclusion` at both, the untwisting condition on the Levi
extension and the identification of radical quotients by a
measure-preserving measurable equivalence as in `RestrictedIntegralStatement`.
Use normalized induction and the given equivalence $U$ of the model
Levi representation restricted to the source with the source Levi
representation. The input and output section maps on the source,
composed respectively with a continuous linear equivalence $R$ and a
continuous linear map $S$, are restriction followed by $U$. The output
section map on the source is injective.

The source height lattice $\Delta$ embeds in the model height lattice
$\Lambda$ by an additive map $b$ with a specified additive left inverse.
Assume $b$ identifies the ordinary Levi heights under inclusion. On the
complex twist tori write $z_0=z\circ b$. For any model and source
fractions $A=N/D$ and $A_0=N_0/D_0$ satisfying `Continues`, the identity

$$
D_0(z_0) S N(z) x = D(z) N_0(z_0) R x
$$

holds for every complex twist $z$ and every input vector $x$. This
formulation includes zeros of either denominator. At imaginary twists
$s,s_0$ with $\mathrm{phase}(b y,s)=\mathrm{phase}(y,s_0)$ for all
$y\in\Delta$, if both denominators are nonzero, one has
$S A(s)x=A_0(s_0)R x$. The given quotient measures fix the normalization.
Existence of the two continuations is a hypothesis.
