# Residual slices and components

For an ordinary parabolic chart in product coordinates $X\times H$, `Coordinates.Components` asks that the ambient identity subgroup be normal, that the radical lie inside it, and that membership of a Levi element in this subgroup agree with membership of its residual coordinate in the identity subgroup of $H$. These are geometric sufficient conditions for the component field of `ECR.Parabolic.Induction`.

`Components.zero` applies the conditions to each point $k^{-1}(mu)k$ of the integration formula. Normality removes conjugation and membership of $u$ removes the radical factor. Consequently a test vanishing on the ambient component prescribed by the residual coordinate has zero normalized constant term there.

Given a bijection $e$ from the GL test space of `GeneralLinearData` to the Schwartz–Bruhat space on $X$, `slices` uses `finiteSchwartzExpansion` in the $X$ variable of the normalized constant term. It transports the GL coefficients back by $e^{-1}$ and uses actual slices at the chosen sample points as residual tests. `slices_expand` recovers the constant term pointwise. `slices_component` applies the preceding vanishing lemma separately to every residual test.

For a distribution on $X$ giving the specified GL character under $e$, `slices_average` identifies the averaged contraction with its evaluation on the fixed-residual-coordinate GL slice times the inverse sheet count. This follows by applying linearity to the same expansion with the residual coordinate held fixed. It gives the contraction independently of any choices of sample points.
