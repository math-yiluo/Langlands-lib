# Meromorphic Weyl products for full $\mathrm O_{2m+2}$ with a wing flag

`FullOrthogonalWingMeromorphicProductStatement` is the p-adic matrix version of the reduction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6. The proposition here is **conditional** on the same-Levi laws below. The statement includes the imaginary-axis regularity described just before Proposition 1.7.2.

## Model and parameter

The group is `fullPoints m d`, with the actual `fullParabolic` and `fullFrame`. The statement quantifies over a witness of `FullParabolicStatement` and assumes closedness and continuity of the Levi projections for all standard parabolics. The block shape uses `stableFlag`. The initial flag has a wing specified by $a\in F$ with $a^2=d$. The block parameter uses the general linear factors without a residual packet. The splitting is `.split`. The frame uses a square root $\rho$ in a characteristic-zero extension of $F$. `BlockPairs` links $X$ to the Weil–Deligne pairs.

The source Levi representation $\pi$ is admissible and irreducible. `IsTemperedFullWingLeviParameter` specifies its tempered parameter with the indicated inducing representations. The parameter belongs to $\pi$ before twisting. Write $\sigma_z$ for the block twist by `fullOrthogonalBlockValuation`. For the second step the representation is `r.act (σ₀ z)` on the same vector space, where `σ₀` denotes the whole twist family. The source form is for `fullLevel`.

## Operators and assumptions

The three lifts $r,s,t$ link the three standard parabolics. The hypotheses give the relative action of $w$, realizations of the weight and folded paths for $w,w'$, a frame realization, a `Correction` for the lifts and the matrix reading of the first representative. These are data for the Tits and scalar calculation of §A.6. The three representatives lie in the same compact open $K$. On the source parabolics with fixed Levi the chamber distance has the stated gallery properties and each $Q$ satisfies $G=QK$.

The unnormalized families `Jπ` and `Jπ'` must satisfy `MeromorphicOn` and `RealizesOn` for their respective parabolics. The quotient spaces carry their Borel structures. `fullOrthogonalArthurMeasure` uses `C.groundMeasure`, the self-dual ground-field measure transported from the local constants. The normalizers are `normalizingFactor` for the frame weights and `C.conventions`. The second set of block characters is $w\,\mathrm{wt}$, and the second pairs are obtained by precomposition with inverse weight transport. `PadicClassical.arrowAt` uses these same data for the shifted epsilon and lambda multipliers. The formula allows arbitrary `wt` subject to the hypotheses. To read the exponents as the inducing twists one uses block characters matching the valuation as in `ExponentsMatch`.

`SameLeviFamily.SourceAxisLaws` requires the chosen normalized source values to have identity diagonal and to compose on all triples of the source parabolics at every purely imaginary $z$. This is the independent same-Levi input. The statement assumes neither a Weyl product nor the local intertwining relation. It does not construct the meromorphic integral families or the geometric and parameter data.

## Conclusion

`LiftProduct.IsMeromorphicProduct` in `PadicProductLaws` gives

$$
T_t(\sigma_z)=\operatorname{Ind}(q.p.\mathrm{cast})\circ T_s(r\sigma_z)\circ T_r(\sigma_z).
$$

Here $T$ denotes the same-Levi operator followed by the scaled left translation. The final cast identifies section values without a further central action. The equality holds for the chosen values at every purely imaginary $z$, with `Lift.HasNormalizedGerm` for each of the three arrows. It also holds for the quotients on one dense open subset of the complex block parameter space. On this same set the source diagonal quotient acts by the identity on all sections. This last clause permits the inverse specialization when the direct lift represents the identity by one.
