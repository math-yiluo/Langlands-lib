# Meromorphic Weyl products for full $\mathrm O_{2m+2}$ with a block parameter

`FullOrthogonalMeromorphicProductStatement` is the p-adic matrix version of the reduction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6. The proposition here is **conditional** on the same-Levi laws below. On p. 25 the authors recall regularity at zero. Here the corresponding conclusion at every imaginary twist concerns all three Weyl operators. For imaginary-axis regularity of same-Levi operators see Arthur, *The Endoscopic Classification of Representations*, Proposition 2.3.1, p. 83.

## Model and parameter

The group is `fullPoints m d`, with the actual `fullParabolic` and `fullFrame`. The statement quantifies over a witness of `FullParabolicStatement`. For every standard flag the parabolic subgroup is closed in `fullPoints m d` and its Levi projection is continuous. The block parameter requires `f₁.wing = none`. For a square root $\zeta$ of $d$ in the algebraic closure, the splitting must satisfy `ForDiscriminant d ζ`. The frame uses a square root $\rho$ in a characteristic-zero extension of $F$.

The source Levi representation $\pi$ is admissible and irreducible. Independently assume `IsFullCorrespondence F cGL`, including determinant compatibility for the central character calculation. `IsTemperedFullBlockLeviParameter` uses `GLNormalization.artinMap F cGL` for the general linear factors of $\pi$ before twisting. The identification $e$ of the residual packet group uses its entire `.X` carrier, retaining the disconnected component. The separate family $X$ assigns representations to weights, and `BlockPairs` links it to the Weil–Deligne pairs.

Write $\sigma_z$ for the block twist by `fullOrthogonalBlockValuation`. For the second step the representation is `r.act (σ₀ z)` on the same vector space, where `σ₀` denotes the whole twist family. The source form is for `fullLevel`.

## Operators and assumptions

The three lifts $r,s,t$ link the three standard parabolics. The hypotheses give the relative action of $w$, realizations of the weight and folded paths for $w,w'$, a frame realization, a `Correction` for the lifts and the matrix reading of the first representative. These are data for the Tits and scalar calculation of §A.6. The three representatives lie in the same compact open $K$. On the source parabolics with fixed Levi the chamber distance has the stated gallery properties and each $Q$ satisfies $G=QK$.

If `f₁.cuts.last = m` and $d$ is square, the residual group is split $\mathrm O_2$. In this no-wing case **both** $w$ and $w'$ must satisfy `FullRelative` between the successive `fullLevel` data. Thus the extension flags agree, and each action preserves the last hyperbolic pair up to sign. This extra condition on the full Levi gives the vanishing last coordinate of the returning coroot sum in `EvenExtendedDefectStatement`.

The unnormalized families `Jπ` and `Jπ'` must satisfy `MeromorphicOn` and `RealizesOn` for their respective parabolics. The quotient spaces carry their Borel structures. `fullOrthogonalArthurMeasure` uses `C.groundMeasure`, the self-dual ground-field measure transported from the local constants. The normalizers are `normalizingFactor` for the frame weights and `C.conventions`. The second set of block characters is $w\,\mathrm{wt}$, and the second pairs are obtained by precomposition with inverse weight transport. `PadicClassical.arrowAt` uses these same data for the shifted epsilon and lambda multipliers. The formula allows arbitrary `wt` subject to the hypotheses. To read the exponents as the inducing twists one uses block characters matching the valuation as in `ExponentsMatch`.

`SameLeviFamily.SourceAxisLaws` requires the chosen normalized source values to have identity diagonal and to compose on all triples of the source parabolics at every purely imaginary $z$. This is the independent same-Levi input. The statement assumes neither a Weyl product nor the local intertwining relation. It does not construct the meromorphic integral families or the geometric and parameter data.

## Conclusion

`LiftProduct.IsMeromorphicProduct` in `PadicProductLaws` gives

$$
T_t(\sigma_z)=\operatorname{Ind}(q.p.\mathrm{cast})\circ T_s(r\sigma_z)\circ T_r(\sigma_z).
$$

Here $T$ denotes the same-Levi operator followed by the scaled left translation. The final cast identifies section values without a further central action. The equality holds for the chosen values at every purely imaginary $z$, with `Lift.HasNormalizedGerm` for each of the three arrows. It also holds for the quotients on one dense open subset of the complex block parameter space. On this same set the source diagonal quotient acts by the identity on all sections. This last clause permits the inverse specialization when the direct lift represents the identity by one.
