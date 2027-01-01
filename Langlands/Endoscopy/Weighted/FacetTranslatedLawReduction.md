# The translated joint height law as a joint law at the target position

The theorem `translatedLaw_of_heightLaw` derives `TranslatedLawStatement` (module
`FacetTranslatedLaw`) from `HeightLawStatement` (module `FacetHeightLaw`). The substitution
of \(n x n^{-1}\) for \(x\) turns the translated joint law on the compact of the position
\(v\) into the untranslated joint law `Inherited.Parabolic.outerMass` on a conjugate compact
at the target position \(v'\). The `outerMass` clause of `HeightLawStatement` at \(v'\) then
compares the two fields. The statement and its source are explained in
`FacetTranslatedLaw.md`. This file does not prove `HeightLawStatement`.

## Data in one field

Over one field \(F\), fix a compact `U` of `Y` at the residual `Z`
of \(v\), an inclusion `i : U.Inclusion U₀`, the restriction
`hf : Y₀.f.Restricts Y.f i.sub i.j` of coordinates, an integral point `n`, and the graded
motion `h₀ : Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀`. The proof
derives the properties of `n` needed in the chart of `Y` from `h₀` through
the restriction.

1. **Lattices.** `targetMap_smul` (from `LeviDescentActual.smul_targetMapLieHom`) says that
   the tangent map of `i.j` intertwines the adjoint actions of rational points. With
   `hf.lattice` and `h₀.lattice` this gives
   `Chart.Coordinates.Restricts.smul_mem_lattice_iff`:
   \(n\cdot X\) lies in the lattice of `Y.f` at \((v', d)\) if and only if \(X\) lies in
   the lattice at \((v, d)\).
2. **Grade maps.** `Transport.Restricts.gradeMap` includes a grade of `t` in the grade of
   `t₀` (`includeGrade`), applies `τ₀` and projects back (`projectGrade`).
   `include_reduce_smul` (from `Chart.Coordinates.Restricts.reduce_map` and
   `Chart.GradedMotion.reduce_eq`) shows that the inclusion of the reduction of \(n\cdot X\)
   at \(v'\) is `τ₀` applied to the inclusion of the reduction of \(X\) at \(v\).
   Thus `gradeMap_reduce` shows that the grade map sends the reduction of \(X\) at \(v\) to that of
   \(n\cdot X\) at \(v'\). When the leading coefficients at \(v\) and \(v'\) have the grades
   as ranges, `gradeMap_bijective` shows that the grade map is bijective. Injectivity
   follows from injectivity of the inclusion and of `τ₀`. For surjectivity take
   \(X = n^{-1}\cdot X'\).
   `gradeMove` is the resulting additive isomorphism. It depends only on the transports,
   on the restriction `i.transport : t₀.Restricts t i.sub` (a proposition) and on `τ₀`,
   so it is the same term for both fields.
3. **Depth bounds.** `Chart.Restricts.splitBound_iff` shows that a geometric Lie vector of the smaller
   chart satisfies the split depth bounds if and only if its image in the larger chart
   does, since in coordinates the image inserts zero at the omitted roots
   (`Chart.Restricts.expand`). With `SplitExistence.targetMapLinear_adjoint` and
   `AffineWeil.sectionsCoeffEquiv_target` (`affineMap_rationalMap`), the bounds part of
   `h₀.carries` gives `Y.C.CarriesBounds v v' n` via `Chart.Restricts.carriesBounds`. The
   central height part of `Chart.Carries` for the chart of `Y` is not used.
4. **The moved compact.** `Compact.move` replaces the compact group \(K\) by
   \(nKn^{-1}\) (`conjugateSubgroup`) and keeps the finite group, which acts on the grades
   at \(v'\) through `gradeMove` (`Residual.transport`). Its fields are proved as for
   `Compact.conjugate` (module `FacetNormalizerCells`), with the lattice motion of step 1
   and the reduction identity of step 2 in place of a graded motion of `Y.f`.
   `Inherited.At.conj_mem_iff` shows, from `Inherited.At.coset_iff` and step 3, that
   \(n^{-1} g n \in K\) if and only if `Y.C.Fixes v' g`. The valuation heights add, and
   the adjoint action of \(n\) is invertible (`Chart.adjoint_inv_apply`). So
   `Inherited.At.move` is a full fixer of \(v'\) (`Inherited.At.Inclusion.target` for the
   data above). `Inherited.At.Inclusion.move` (`targetInclusion`) includes it in the
   conjugate `U₀.conjugate h₀` of the enclosing full fixer, and
   `Inherited.At.Inclusion.move_action` shows that the permutation of the enclosing grade
   at \(v'\) induced by \(g\) is the permutation at \(v\) induced by \(n^{-1} g n\),
   carried along `τ₀` (`Equiv.permCongr`).
5. **Change of variables.** By `measure_conjugate_preimage`, if a Haar measure gives mass one
   to an open subgroup containing \(n\), then \(g \mapsto n^{-1} g n\) preserves the
   measure of every set. Left translation preserves the measure, and right translation by
   \(n\) multiplies it by the modular character at \(n\), which is one because right
   translation by \(n\) preserves the subgroup. This applies to
   `RationalLie.groupHaar Y.base.model` and the integral points
   (`RationalLie.groupHaar_self`). In `Inherited.Parabolic.translatedMass_eq_outerMass`
   the event defining `outerMass` on the moved compact is the preimage under
   \(g \mapsto n^{-1} g n\) of the event defining `translatedMass`. The heights agree
   because \(H_Q(n \cdot n^{-1} g n) = H_Q(g n) = H_Q(g)\) for integral \(n\)
   (`LocalParabolic.height_mul_of_mem_integralPoints`). Step 4 identifies the permutations.
   The compacts correspond in the same way. Hence (`translatedMass_eq_target`)
   `J.translatedMass U i d n H σ` is the `outerMass` of the moved compact and its inclusion
   at the permutation `(τ₀ d).toEquiv.permCongr σ`.

## Both fields

`translatedLaw_of_heightLaw` rewrites both sides by `translatedMass_eq_target`. The two
moved compacts lie over the same residual `Z.transport (i.transport.gradeMove τ₀ _)` of
`t` at \(v'\), the second argument being a proof, and the two enclosing conjugates over
`Z₀.transport τ₀`. The `outerMass` clause of `HeightLawStatement` at the position \(v'\),
with the transport `t₀` and the finiteness of the grades at \(v'\) from `finiteGrade`, gives
the equality.
