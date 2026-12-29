# Positive subgroup measures for full matching

The construction applies the measure convention of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.8 and 4.4, to the surviving twists of §§5.3–5.4. It uses the preimage of the Levi in the full derived cover for the matching in §6.3.

`FullTwists` starts with one regular argument, a twisted Levi model and a `PositiveAmbient` comparison. The connected measures are identified with measures on one torus \(T\) whose positive subgroup has common mass \(b>0\). Let \(c(T)\) be its index in the largest compact subgroup. The latter has volume \(v=c(T)b\). The pinned Levi, neutral conjugacy, surviving classes with finite labels, exponential positions and full transfers are specified on the row after dividing the stabilizer measures by \(v\).

`Ramified` supplies rational chambers, unramified source tori, ramified target tori and neutral roots at the charts. `Ramified.zero` applies the normalized cancellation theorem and cancels the nonzero scalar \(v\) in `divided_transfer`.

For the ordinary comparison, `Compared` supplies the barred faces and standard vertex charts. `Compared.transferred` applies `FullTransfer.transferred_standard` and the same change of measures to prove that the original transferred sum is the ordinary barred Lie sum multiplied by

\[
  f=\frac{1}{v}\left(\frac1n\sum_y m_y^{-1}\right),
\]

where \(m_y\) is the compact mass ratio on the covering fibre. The surviving count and all masses are positive, so `factor_pos` gives \(f>0\).

`lower_order` transports the lower stabilizer through the Jordan comparison, the shift of rational class and the original torus identification. The resulting topological group isomorphism preserves the compact order. For any choices of refined tori, `twist_weight` substitutes \(m_y=c(Z_y)c(U_y)/c(T)\) and cancels \(c(T)\) before summing. Here \(Z_y\) is the central torus of the reduction and \(U_y\) the covering stabilizer. Thus `factor_positive` gives

\[
 f b = \frac1n \sum_y \frac1{c(Z_y)c(U_y)}.
\]

The formula allows different covering orders at different twists.
