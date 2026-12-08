# Reduction of the stable orbital limit

Shelstad's unitary compact Cartan limit in *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*, manuscript pp. 2.19–2.21, combines smooth extension of the regular stable integral with the ordinary derivative limit. The theorem `unitaryStableOrbitalLimit_of_smoothExtension_and_derivativeLimit` implements this implication for the three statements in `UnitaryCartan`.

The proof transports the ordinary orbit package of each limiting real class to each of its Weyl translates. The compact-form normalization at a translate has the same volume ratio as the original one. With \(\Phi_w\) the resulting ordinary normalized functions, `unitaryWeylAlternatingSum` forms
\[
\sum_{w\in W} \operatorname{sgn}(w)^{-1}\Phi_w(w\theta),
\]
where \(w\theta\) denotes `permuteUnitaryAngles w θ`. The signs put every summand over the same Vandermonde. At a regular point the stabilizer ratio is one, so counting the Weyl representatives of each ordinary class gives \(|W(G,T)| V(\theta)F(\theta)\), where \(F\) is the smooth stable extension and \(V\) the Vandermonde. One regular stable-class package suffices to construct the packages needed at all regular angles. If there are no such packages, the regular estimate follows directly.

On the open regular set the collision derivative of the sum is the sum of the transported collision derivatives. Each orientation factor acts on the Vandermonde derivative in the ordinary limit, where it cancels the inverse Weyl sign. The singular stabilizer ratios count the ordinary classes with the same factor \(|W(G,T)|\). The derivative therefore tends to the product of \(|W(G,T)|\), the collision derivative of \(V\) at \(\theta_0\), the compact-form volume ratio, and the signed stable integral at \(\theta_0\).

On that same set the alternating sum agrees locally with the smooth product \(|W(G,T)|VF\). Its collision derivative tends to the derivative of that product at \(\theta_0\). The lower derivatives of \(V\) vanish there, so the product derivative equals \(|W(G,T)|\) times the leading Vandermonde derivative times \(F(\theta_0)\). Density of the regular set gives uniqueness of these two limits. Cancelling the nonzero factors identifies \(F(\theta_0)\) with the volume times the signed stable integral. Continuity and agreement with every regular package give the required uniform estimate.
