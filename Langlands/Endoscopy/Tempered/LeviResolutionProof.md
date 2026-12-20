# Lifting a Levi resolution to the restricted induction

`leviResolution` proves `LeviResolutionStatement`. It constructs the `BlockResolution` of the paired self-maps from `LeviSections.Decomposition`, taking the restriction equations for the normalized operators and the diagonal equations for the extensions as hypotheses.

## Restriction and the identity

Write $Q=P\cap H$ and $I=\operatorname{Ind}_Q^H$ for smooth induction. For each occurrence $b$, inflate $\rho_b$ along the Levi projection and twist by the given half character before restricting to $Q$. Denote the resulting $Q$-representation by $V_b$. Since $H$ is open and $G=PH$, `openSubgroupInductionEquiv` gives an equivalence $E_b$ from the restriction of the full normalized induction to $I(V_b)$. Its forward map restricts sections to $H$ and its inverse extends them by covariance.

For the inducing inclusion $i_{bk}$ and projection $p_{bk}$, use the following maps on sections of the piece $I(\delta_{bk})$ and the full induction.

$$
 j_{bk}=E_b^{-1} I(i_{bk}),\qquad q_{bk}= I(p_{bk}) E_b.
$$

The identity $E_b E_b^{-1}=1$ gives $(j_{bk}f)(h)=i_{bk}(f(h))$ for $h\in H$ (`includeSection_eval`). Each $j_{bk}$ is injective by `smoothInducedMap_injective` and injectivity of the inverse equivalence. Admissibility of the full induction passes to $H$ by `isAdmissible_restrict_openSubgroup`, then to each piece by `isAdmissible_of_injective`.

To check $\sum_k j_{bk}q_{bk}=1$, apply the injective map $E_b$ and evaluate at $h\in H$. Linearity of evaluation reduces the claim for a section $f$ to $\sum_k i_{bk}p_{bk}(f(h))=f(h)$, exactly `Decomposition.resolve` at that vector.

## Diagonal blocks

Fix $b,k$ and suppress the indices. Write $R$ for the normalized map, $A$ for its paired Levi extension and $S$ for `ParabolicModel.Operator.selfMap`. By definition $S$ applies $R$ and then postcomposes by $A$. Thus

$$
 (q S j f)(h)=p\big(A((R j f)(h))\big).
$$

For an untagged piece, `Decomposition.exchanged` writes $(R j f)(h)=i(x)$ and gives $pAi(x)=0$. Hence the diagonal vanishes.

For tag $d$, let $e$ be the equivalence supplied by `Decomposition.fixed` and let $e'=I(e)$ via `smoothInducedEquiv`. For a section $f$ of $I(\sigma_d)$ set $y=(T_d f)(h)$. The restriction equation, applied to $(e')^{-1}f$, gives $(R j (e')^{-1}f)(h)=i(e^{-1}y)$ because $e'(e')^{-1}f=f$. The extension equation $e p A i=B_d e$ now gives

$$
 \big(e' q S j (e')^{-1} f\big)(h)=e p A i(e^{-1}y)=B_d y.
$$

This identifies the conjugated diagonal with $I(B_d)T_d$, the operator `LeviSections.paired`. The construction uses the original finite index sets and tag function. Consequently the count of every tag and the assertion that it occurs agree by definition, including repeated occurrences.
