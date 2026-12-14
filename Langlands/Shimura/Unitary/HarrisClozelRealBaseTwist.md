# Local action of the division twist over the totally real field

Let $F/E$ be the CM extension and $D$ the central simple unitary datum with division algebra $A$. Denote the unit group of $A$ viewed over $E$ by $G_e$. The automorphism `divisionRealBaseTwist` of $G_e(\mathbb A_E)$ is the conjugate of `divisionAdelicInvolutionContinuous` by `divisionRealBaseAdelicEquiv`.

For every place $v$ of $E$, `divisionRealBaseLocalTwist` is a continuous group automorphism on $G_e(E_v)$. Its formula in $(E_v\otimes_E A)^\times$ is $u\mapsto\sigma_v(u^{-1})$ for the scalar extension of the involution of $D$ (`divisionRealBaseLocalTwist_units`). `atPlace_divisionRealBaseTwist` and `divisionRealBaseTwist_ofPlace` show that the twists commute with projection and insertion at $v$. This formulation allows two places of $F$ above $v$ to be exchanged within the same local group.

`divisionRealBaseInfiniteTwist` is the product over infinite places. It commutes with the adelic twist under projection and insertion (`infinite_divisionRealBaseTwist`, `divisionRealBaseTwist_ofInfinite`). Theorem `divisionRealBaseInfiniteTwist_apply` identifies it with `divisionInfiniteInvolution` via `divisionRealBaseInfiniteEquiv`.

## Origin and proof

The formula after projection follows from `divisionRealBaseAdelicEquiv_atPlace`, `divisionAdelicTensorUnitsEquiv_involution` and `AlgebraInvolution.changeCoefficients_involution`. The local map is continuous because it is obtained by insertion, the global twist and projection. Applying this identity twice and using `divisionAdelicInvolution_involutive` shows that the local inverse equals the same map. For insertion, compare projections at each place, using preservation of the identity away from the inserted place.

At infinity, `InfiniteAdelicGroupPoints.completions` gives the product coordinates. The projection identity follows componentwise and insertion also uses triviality of the finite components. Finally, apply the injective inclusion of the infinite group and use `divisionRealBaseAdelicEquiv_ofInfinite` and `divisionAdelicInvolution_ofInfinite` to identify the two infinite actions.
