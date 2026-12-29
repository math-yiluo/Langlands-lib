# The two Whittaker equations for complete flags

This is a conditional specialization of AGIKMS v3, Theorem 1.8.1, using the normalization of §1.7 and the reduction of §§2.1–2.3. The group has a real or complex matrix model with a `ClassicalForm.FlagPair` whose labels are distinct. The assumptions include an `InducingDatum` for the full Levi, `FlagCharts` for its restriction to the zero Levi, and `RealTrace` at the target label. In particular, the root spectra, compact weights, generic cells, translations and split wall geometry remain inputs.

`FlagPair.unique_value` first constructs the unique regular value for the normalized integral `RealTrace.splitData`. The irreducible coefficient space is nontrivial, so Hahn–Banach supplies a continuous form of norm one. `FlagPair.geometry` makes it a common form for all the charts. The result follows by `SplitGeometry.exists_unique_value`. This step uses neither the stabilizer nor `CuspidalJacquetExistence`.

`RootSpectrum.FlagComparison` asks for a single operator $A$ at the inducing parameter $t$. For each integral presentation matching the split measure and ground product, its regular values are exactly $A$. For every nonzero continuous inducing form there must also be a family of entire Jacquet functionals at each label, nonzero at every parameter. Suppressing the transported parameters, the same families satisfy

$$
\Omega_j\circ A=\Omega_{\mathrm{base}},\qquad
\Omega_j\circ A=\Omega_\varepsilon\circ L(\varepsilon).
$$

The second equation ranges over compact labels in the base chamber whose lifts carry the inducing subgroup. Here $L(\varepsilon)$ sends the section $F$ to $g\mapsto F(g\varepsilon)$ on the indicated model. No determinant predicate is inferred from these label conditions.

`FlagPair.comparison` uses `HasValue.eq_of_matches` for the first requirement and applies `SplitGeometry.equations` separately for every nonzero form. The latter requires `CuspidalJacquetExistence` and a Levi symmetry for each form. Uniqueness follows by using the split presentation itself in the common value property. `ordinary_comparison` obtains all the symmetries from equivalence with the pullback by a compact Weyl lift of the pair to itself. `twisted_comparison` uses the full pullback by the inverse twist followed by conjugation, allowing a different target pair. Both use the scalar action on the full inducing representation to preserve every inducing form.
