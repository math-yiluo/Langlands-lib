# Inverse splitting class at a Kostant point

This is a consequence of `kostantNormalization` for the orbit factor defined by `LieSplitting`. Let \(x\) be the initial rational Lie point, let \(g\) diagonalize it and let \(u x\) be the desired rational Kostant value. The geometric splitting has torus term \(r_\sigma\) and normalizer term \(n_\sigma\).

`LieSplitting.KostantData` requires split coordinates as in `KostantChart`, with good characteristic, a principal expansion and the associated root maps. In these coordinates \(g r_\sigma g^{-1}\) is the product of coroots evaluated at the Cartan root values over the inversion set. The element \(g n_\sigma g^{-1}\) is a product of the simple lifts along one reduced expression for the corresponding Weyl element. These conditions are on the two parts of the splitting separately.

`KostantData.value` applies `kostantNormalization` at the new rational point with its transported stabilizer coordinates. The theorem supplies a diagonalizer \(C\) taking \(gx\) to \(ux\). Its cocycle satisfies the correction formula for every reduced expression, in particular the one in the splitting data. Multiplying the two terms gives

\[
 C^{-1}\sigma(C)=g(r_\sigma n_\sigma)g^{-1}.
\]

`value_of_correction` uses \(Cg\) as transporter to the same point. Its transporter cocycle is exactly \(r_\sigma n_\sigma g^{-1}\sigma(g)\), so the inverse splitting cocycle cancels it pointwise. The value of the orbit factor at \(u\) is therefore the explicit root product \(L\), for any torus character. This step places no unit or unramifiedness condition on the Cartan root values.
