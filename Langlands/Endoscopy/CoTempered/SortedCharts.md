# The sorted arrow in the coarse induction

The sorted standard module of AGIKMS, §§6.4–6.5, has a residual factor
which can itself be induced. The arrow in the Weyl diagram uses the
finer parabolic. `SortedModel.Refined.Charts` describes the change of
coordinates at the marked parameter, for use in Theorem 6.5.1, Step 1.

`Series.atParabolicEquiv` induces a Levi equivalence after identifying
the two copies of the parabolic. On the source side this gives `fine`
with values in the direct induction of the refining representation.
On the translated side one first induces the given equivalence to the
translated refining representation, then expands the induction in stages
and uses `changeValues` to obtain the product model of the coarse Weyl
translate. The second Levi equivalence in that step and the extension
on the product representation are explicit inputs.

For the actual sorted arrow \(R\) at zero, `operator` has normalized
part
\[
 \mathrm{target}\circ R\circ \mathrm{fine}^{-1}\circ
 \mathrm{source},
\]
where `source` is the identification from the coarse induction with the
direct fine induction. Thus `topZero` holds by definition. `Factors`
still requires the factorization of the extended operator into the
specified list of actions and the residual map. It gives a decomposition
of this particular operator.

For the maximal arrow, `Series.normalized_of_compact` reduces equality
of the normalized maps to equality of inducing values in product
coordinates on the compact open subgroup. The target evaluation formula
and the identity for the transported normalized operator give equality
after the value equivalence. Injectivity of that equivalence and of
compact restriction finish the argument.
