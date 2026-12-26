# Original-place measures and the normalizing modulus

This construction concerns the ordinary induction terms for the Hecke
spaces and measured unipotent orbital integrals in J. Arthur, *A stable
trace formula I. General expansions*, §1, pp. 13–14, 18–19, (1.4), and
§2, pp. 30–34. It uses a parabolic integral with an explicit measure
convention and identifies its value on the unipotent series.

Let $x$ be a lift in a series indexed by a finite type. The source
representatives have semisimple factor $1$, so `normalize_outside` gives
unipotence of $x$. Each nonnegative integral power of $x$ gives a rational
unipotent class on the same component. Since the component indices inject
into the finite series, two distinct powers determine the same class.
A central correction moves the resulting conjugator into the source
height group. Thus the corresponding powers of any positive character
value agree. Strict monotonicity of powers for a value greater than one,
and strict decrease for a positive value below one, prove
`UnipotentSeries.character_eq_one`.

`LeviInduction.Parabolic.modulus` restricts the Haar modulus of the Levi
action on the radical along the source embedding $e$. `IntegralFormula`
requires compact Haar mass one and a constant-term representative $g$
for each $f$ satisfying, on the indicated source component,
$$
 g(a)=\delta_P(e(a))^{1/2}\int_U\int_K f(k^{-1}e(a)uk)\,dk\,du.
$$
Here the square root is the positive one. Applying the character lemma
to the modulus, which is invariant under conjugation, removes this factor
on all conjugates of the specified representative. This proves
`IntegralFormula.normalized`.

`RawFamilies.Parabolics` takes the Levi data and order, finite local
representatives for the ambient group and compatible topological and
algebraic parabolic data with `IntegralFormula` at each source label.
`RawFamilies.original` constructs the `Original` used at all subsequent
enlargements. The raw families supply finiteness of both label sets from
single-place finiteness. The Hecke realization gives smoothness and
compact support modulo the center. Under pointwise approximation on the
Levi spaces, `exists_nonzero` gives the local tests for compact finiteness.
`RadicalModel.ae_cells` supplies the assertion along the radical, and
`Parabolic.radicalMeasure` constructs the induction measure for precisely
the raw series chosen on the two groups.

The construction uses the proved unipotent boundedness result and takes
as premises the raw lift, radical support, conjugacy measure, orbital
measure expansion, parabolic conjugacy measure and radical cell statements.
Existence of the parabolic data, the normalized integral formula and
pointwise approximation are separate hypotheses.
