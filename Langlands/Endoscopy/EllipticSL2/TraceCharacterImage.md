# Simultaneous character integrals of elliptic SL₂ transfers

For the quadratic norm-one tori in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, consider an arbitrary indexed family over one real or p-adic field. The following image formulas are derived from `TraceImage` by Fourier analysis on the tori. They use the genuine and auxiliary comparison of `CharacterImage` in the conventions of Kaletha, *Covers of reductive groups and functoriality*, §§4.5 and 4.7.

At each index fix the nonsquare radicand $d_i$, a Haar measure $dt_i$, the pinning parameter $t_i$, and the real character parameter $a_i$ or p-adic additive character $\psi_i$. Put $L_i=\mathrm{realLambda}(a_i)$ or $L_i=\mathrm{padicLambda}(d_i,\psi_i)$ respectively. Prescribe complex numbers $c_i(\theta)$ indexed by continuous complex characters of each torus. Use the convention $\int g_i\theta\,dt_i$.

Both `RealTransferCoefficients` and `PadicTransferCoefficients` require `GeneratorCompatible`. Whenever $d_i=d_j r^2$ with $r$ a unit, let $E$ send $a+b\eta_i$ to $a+rb\eta_j$. The condition reads

$$
\frac{c_i(\theta)}{\kappa_i(t_i)L_i}
 = \frac{c_j(\theta\circ E^{-1})}{\kappa_j(t_j)L_j}.
$$

It includes inversion by taking $i=j$ and $r=-1$. There are two different regularity conditions.

* Over the reals every sequence $c_i$ has finite absolute moments of all nonnegative integer orders in the circle weights, as in `RapidRealCoefficients`.
* Over a p-adic field every $c_i$ has finite support.

`exists_realTransfers_coefficients_iff` and `exists_padicTransfers_coefficients_iff` say that the respective conditions exactly characterize the coefficients obtained from a single group test by ordinary transfer, with regular stable integrals fixed to those of any given group test. The corresponding theorems ending in `characterIntegrals_iff_generatorCompatible` characterize the same image for the genuine transfer together with all continuous auxiliary characters. They use the measures and dual characters of `HasCharacterIntegrals`.

For necessity, the ordinary transfers are trace compatible. Apply `traceCompatible_iff_generatorCompatible` using separation of points by characters, and use rapid decay of the coefficients of a smooth circle test or finite Fourier support of a locally constant test. For sufficiency, construct each test by `realCharacterSeries` or `characterPolynomial`. The coefficient formulas for these constructions and character separation recover trace compatibility. Then the existence theorem in `TraceImage` supplies the single group test. The integral comparison for each index gives the two results for covers and auxiliary data.
