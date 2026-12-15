# A CM period form on the geometric special fibre

For a `VirtualCMModel`, `modelAction` extends the action of the ring of
integers on the model to rational endomorphisms. `complexAction` is its pullback
along the complex point determined by the trait embedding and the inverse
comparison of fields. Its values on integral elements are given by ordinary
base change. On the geometric special fibre, `modelAction_geometric` compares
the twice pulled back action with `geometricAction`. They coincide on the ring
of integers, hence on fractions by cancellation of the image of the denominator.

`geometricPolarization` pulls the initial polarization of the trait back to
the geometric special fibre. For any complex exponential system,
`exists_geometricPeriod` gives a regular period frame and Riemann form on the
complex fibre whose normalized rational form admits a compatible away frame
for this geometric polarization. Indeed, the CM degree supplies the dimension
identity for `regularCMFrame`. Apply `exists_periodForm`, then identify the
complex frame with one on the trait. Every level coprime to $p$ is invertible
there since its residue is nonzero. Use `regularAwaySpecialize` to move to the
geometric point over the closed point and invert the two base change
comparisons. This construction keeps the rational form in its original complex
coordinates throughout the specialization.
