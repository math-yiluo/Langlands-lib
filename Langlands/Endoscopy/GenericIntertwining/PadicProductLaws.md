# The p-adic Weyl product formula on families of induced representations

These definitions express the common input and conclusion of the classical matrix versions of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6. They separate the two same-Levi laws from the formula for Weyl operators and specify the meaning of regular and meromorphic equality. The additional diagonal condition makes the identity and inverse specializations available on the same open set.

## Same-Levi input

Write $S$ for the parabolics of a fixed Levi, $K$ for the compact subgroup used to test flat sections and $\sigma_z$ for a twist. At each purely imaginary $z$, `SameLeviFamily.SourceAxisLaws` requires the chosen value of $R_z(Q,Q')^{-1}I_z(Q,Q')$ to have identity diagonal and to be multiplicative on triples in $S$. Here $I$ is the unnormalized family, $R$ the scalar normalizer, and the first argument $Q$ is the source. These are the diagonal law and Arthur's (2.3.9), *The Endoscopic Classification of Representations*, §2.3, or the corresponding laws of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §3.3. The choice `SameLeviFamily.normalizedValue` has a zero fallback. Requiring the diagonal identity on **all** sections has content even when existence of regular values has not been assumed. Multiplicativity alone would hold for the zero family.

## Weyl operators

For lifts $r,s,t$ from $D$ to $E$, from $E$ to $H$ and from $D$ to $H$, respectively, let $p$ be the lift product datum. `LiftProduct.IsMeromorphicProduct` uses the translated representation $\tau_z=r\sigma_z$ for the second arrow, with its own family $I'$ and normalizer $R'$. The scalars $c_1,c_2,c$ multiply the left translations in `Lift.normalizedOperator`. The product formula is

$$
T_t(\sigma_z)=H(\mathrm{cast}_p)\circ T_s(\tau_z)\circ T_r(\sigma_z).
$$

The cast identifies the final inducing representations by identity on values. On the imaginary axis the equality uses chosen normalized values. Each of the three operators must have `Lift.HasNormalizedGerm` there, meaning analytic continuation for every flat section tested by point evaluation and a linear functional, with agreement with the locally regular values. On one dense open subset of the complex parameter space the equality uses the quotients themselves. On that same subset the diagonal quotient for $D$ must act by the identity on every section. No assertion about the raw quotients at a pole is part of this definition.

## Compact picture and measures

`LiftProduct.twist_flat_and_separating_finite` collects the geometric inputs of `PadicMeromorphicProductStatement` for block twists. The continuous block valuation is trivial on the projections of the compact intersection of each parabolic with $K$. Using the cover by $QK$, `unramifiedFlat` extends sections with fixed restriction to $K$. The chamber distance gives finite separating sets in the source. Conjugation by the first lift carries the set between the two pullbacks bijectively onto the separating set for the second arrow.

`PadicClassical.Constants.groundMeasure` transports the additive Haar measure of the local constants from the base extension to the ground field. The character is transported back along the same identification. `isSelfDual_of_isBaseCharacter_iff` preserves self-duality, so the measure entering the parabolic integrals is tied to the one used for the local factors.
