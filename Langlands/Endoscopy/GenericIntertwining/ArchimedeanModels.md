# Smooth normalized induction in the Whittaker equations

This is the archimedean model for the identities in AGIKMS, arXiv:2410.13504v3, Theorem 1.8.1 on p. 27. The change of realization by inversion also occurs in the discussion of the archimedean conventions in §2.6. The underlying group is a linear real reductive group in the sense of `Langlands.RealReductive`. Complex groups can be treated as real groups when supplied with such a realization.

For a parabolic pair $P$ with Langlands decomposition $MAN$, `SmoothModel.Ind` uses `normalizedInductionTranslation` on the smooth induced sections for a Hilbert representation $\sigma$ of $M$ and a complex parameter $\nu$ on the real split Lie algebra (a real-linear form with values in $\mathbb C$). In this convention $F(g)=f(g^{-1})$, so $G$ acts by left translations. In particular

$$
 F(gm\exp(X)n)=e^{-(\nu+\rho_P)(X)}\sigma(m^{-1})F(g).
$$

`WeylLift P Q` specifies the representative and the two pullbacks along $m\mapsto w^{-1}mw$ and its analogue on the split component, with their conjugation identities. `act` pulls back the Hilbert representation and `parameter` the split exponent. `Operator` goes from the $P$-induction to this $Q$-induction.

For a lift $\varepsilon$ from $P$ to $S$, `Carries` requires that the target unipotent radical conjugate into the source one and that the two $\rho$ forms correspond. Then `left` is the intertwiner $F(g)\mapsto F(g\varepsilon)$. Its smoothness follows by transporting the word of right derivatives through $\operatorname{Ad}(\varepsilon^{-1})$ and using the exponential conjugation formula. Moving $m,\exp(X),n$ across $\varepsilon$ gives the target covariance, and left translations commute with this right translation. Reverting to $f$ yields exactly $(L(\varepsilon) f)(g)=f(\varepsilon^{-1}g)$.

`WhittakerEquation` is the equality $\Omega^w\circ T=\Omega$, also typed for distinct parabolics as in the twisted general linear case. `ExceptionalEquation` uses $\Omega^\varepsilon\circ L(\varepsilon)$ on the right, where $\Omega^\varepsilon$ lives on the $S$-induction. The latter applies with $Q=P$ in the determinant-minus-one case. Both predicates concern algebraic character-equivariant linear forms on the smooth sections. Normalization of $T$, continuity and Jacquet integral realizations of the forms, and the generic tempered hypotheses of the theorem are separate from these equation definitions.
