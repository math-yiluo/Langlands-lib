# Translated height laws from filtrations on the target grades

`heightLaw_of_hecke` reduces [the four height and volume comparisons](FacetHeightLaw.md)
to the following hypotheses of [the single-field Hecke formula](FacetHeckeFormula.md).

* `HeckeFormulaStatement` holds in each of the two field universes.
* `HeckeIndexStatement` holds in the first.
* `IwahoriWeylLiftStatement` holds in the second.

The two field universes are independent. The proof uses only the existence
of lifts in the last hypothesis. It does not assume that lifts in the two
fields can be made to induce identical maps between grades. The key is to
compare what those maps do to the filtrations in `Transport.Sends`.

## Equality of pullbacks

Let \(t\) be a transport over a field \(k\), let \(v,v'\) be rational toral
points and write \(G_{v,d}\) for `t.grade v d`. For two families of additive
isomorphisms \(\tau_d,\tau'_d:G_{v,d}\to G_{v',d}\), the predicate
`t.SameFiltrations τ τ'` requires
\[
  \tau_d(z)\in F_{v',y,d,s}
  \quad\Longleftrightarrow\quad
  \tau'_d(z)\in F_{v',y,d,s}
\]
for every \(t\)-position \(y\), rational \(d,s\) and \(z\in G_{v,d}\).
Here \(F_{v',y,d,s}\) denotes `t.filtration v' y d s`, and membership
uses the underlying residue vector of the grade element.
`SameFiltrations.precomp` permits precomposition on the source by
pointwise equal families of grade automorphisms.

This predicate comes from the factorization in
[`Transport.Indexes`](FacetIwahoriHecke.md). In the notation of that
definition, \(\tau_d(z)=\sigma_d((z_2 z' z_1)z)\), with \(\sigma\)
transporting the filtrations by a motion \(n\). Replace \(\sigma_d\) by
\(\tau'_d\circ\tau_d^{-1}\circ\sigma_d\). Since \(ny\) is a position
whenever \(y\) is, equality of pullbacks at \(ny\) preserves the
`Sends` condition. The residual factor stays the same, and the new
factorization gives \(\tau'\). This proves `Indexes.of_sameFiltrations`.

For two graded translations with equal pullbacks and equal central
heights in the common flat, `Inherited.Parabolic.fibreLaw_eq_of_sameFiltrations`
uses indices supplied by the first field. The preceding argument
transfers those indices to the second. The two applications of the
formula thus give the same coefficient at every height.

## Constructing a matching translation

In the setting of `HeightLawStatement`, fix \(v,v'\), a central height
\(b\) in the common flat and an element \(m\) in the first field as in
the translated comparison. The geometric bounds imply equivalences of
the rational lattices at every depth by extending the adjoint action to
the separable closure. Applying `exists_gradeEquiv_of_lattice_iff` to
the rational adjoint equivalence gives the induced family \(\tau\)
(`Chart.CarriesBounds.exists_gradedTranslation`).

`Inherited.Parabolic.exists_sameFiltrations` takes indices of this
translation, with motion \(n\), map \(\sigma\) and residual element
\(a=z_2 z' z_1\) as above. Lift \(n\) to \(g\) in the second field.
The root values of \(nv\) and \(v'\) agree, so their geometric bounds
are identical. Thus \(g\) induces maps \(\rho_d:G_{v,d}\to G_{v',d}\).
They transport the filtrations by \(n\), by
[`GradedTranslation.sends`](FacetHeckeFiltration.md). For any target
position \(y\), both \(\sigma_d(az)\) and \(\rho_d(az)\) belong to the
cut at \(y\) exactly when \(az\) belongs to the corresponding cut at
\(n^{-1}y\).

Choose a representative \(u'\) of \(a\) in the second compact by
surjectivity of its reduction. The product \(m'=gu'\) induces
\(\tau'_d(z)=\rho_d(az)\), hence has the required pullbacks. Its central
height is the evaluation of \(b\) by `Lifts.valuationHeight_eq_flatHeight`,
the index condition on the displacement, and vanishing of the central
height on the compact.

## Averaging and assembly

`Inherited.Parabolic.mass_eq_of_hecke` replaces the given translation in
the second field by \(m'\). They carry the same bounds and have the same
central height, so `At.coset_iff` and invariance under right factors in
the compact give equal normalized masses. The images of the two compacts
on all source grades are both the image of the common residual group.
For right factors with the same grade permutations, precomposition
preserves equality of pullbacks and the central heights stay unchanged.
The fibre comparison therefore applies on each pair of matching cosets
of the grade kernels. `joint_eq_of_fibreLaw` with the trivial visible
action gives the equality of height probabilities.

Finally `heightLaw_of_hecke` uses [`At.volume_eq`](FacetVolumeFactor.md)
for the volume clause. For the joint laws, `fibreLaw_translation_of_hecke`
and `fibreLawStatement_iff` give `FibreLawStatement`. Applying
[`outerMass_of_inputs`](FacetHeightLawAssembly.md) with `kernelRefinement`
in each field and `inclusionImage` gives the law for enclosing grades.
The identity inclusion gives the ordinary action law. The translated
clause is `mass_eq_of_hecke`.
