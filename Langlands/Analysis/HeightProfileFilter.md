# Filtering compact height profiles by reflected multipliers

`smoothHeightProfiles` is the complex submodule of smooth compactly supported functions of a single real height coordinate. `heightProfileEval z` is the linear functional given by `compactHeightLaplace` at the constant parameter $z$. The proof uses integrability of the continuous, compactly supported integrands. Reflection $Rf(x)=\overline{f(-x)}$ preserves this space. Changing variables and conjugating the integral gives
$$L_z(Rf)=\overline{L_{-\bar z}(f)}.$$

## Derivation

Given a finite family $D_i$ acting on profiles with multipliers $H_i(z)$, define
$$Bf=f-\delta\sum_i D_i(R(D_i(Rf))).$$
A linear functional vanishing on every range $D_i$ is unchanged by all iterates of $B$. The reflection identity shows that applying $B$ multiplies the transform by
$$b(z)=1-\delta\sum_i H_i(z)\overline{H_i(-\bar z)}.$$
Induction gives the multiplier $b(z)^n$ for $n$ iterations. On the imaginary axis the sum is $\sum_i |H_i(z)|^2$. If this is bounded above by $M$, choosing $\delta=1/(1+M)$ gives $|b(z)|\le 1$ on that axis, strictly below one wherever some $H_i(z)$ is nonzero.

This construction is motivated by Gram integrals with a source and a target profile evaluated at different imaginary frequencies. The weak bound can be used on one factor while the strict bound gives decay of the other. It uses only the action of the multipliers on profiles and the stated vanishing for the functional.
