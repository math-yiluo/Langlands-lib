# The Kostant section from the restriction of invariants to the slice

This module derives the existence of the section in
`Langlands.Ngo.KostantSection` from the bijectivity of restriction of
invariant functions to the slice. Let \(v_1,\dots,v_n\) be a
basis of the centralizer \(\mathfrak z=\mathfrak g^{x^+}\)
(`principalCentralizer p`). Write
\[
  \xi_S = x^- + \textstyle\sum_i X_i v_i
\]
for the universal point of the slice \(x^-+\mathfrak z\) over the polynomial
ring \(k[X_1,\dots,X_n]\). Let \(j\colon C\to k[\mathfrak g]\) be the inclusion
of the adjoint invariants, precomposed with the inverse of a restriction
isomorphism \(e\) onto the Weyl invariants \(C\). Write
\(\psi = \mathrm{ev}_{\xi_S}\circ j\colon C\to k[X_1,\dots,X_n]\).

`existsUnique_isKostantSection_of_slice_bijective` proves the following. If
\(\psi\) is bijective, then the characteristic map `characteristicMapOf p e`
has a unique Kostant section. `existsUnique_isKostantSection_of_bijective`
states the same thing for any map satisfying `IsCharacteristicMap p χ`. There
the basis is indexed by `Fin (Module.finrank ℤ (characterLattice p.torus))`,
and the hypothesis is the bijectivity of evaluation at
\(x^- + \sum_i X_i v_i\) on the adjoint invariants themselves. Thus
restriction to the slice is assumed to identify the invariant functions
with the coordinate ring of the slice. This reduction works in every
characteristic.

## Slice points

`slicePoint p v A b` is the point \(x^-+\sum_j b_j v_j\) of the Lie algebra
over a commutative \(k\)-algebra \(A\), with \(x^-\) and the \(v_j\) carried
over from \(k\) by change of coefficients. `map_slicePoint` sends slice
points to slice points along any algebra map. In particular every slice
point is the image of \(\xi_S\) under \(X_j\mapsto b_j\)
(`aeval_slicePoint`). By naturality of evaluation
(`Lie.evaluation_naturality`), evaluation at a slice point factors through
evaluation at \(\xi_S\) (`evaluation_slicePoint`).

`inKostantSlice_iff` identifies the predicate `InKostantSlice` with being
of the form `slicePoint p v A b`. The \(A\)-span of the image of
\(\mathfrak z\) equals the span of the images of the basis vectors, because
each vector of \(\mathfrak z\) is a \(k\)-combination of the basis. Then
`Submodule.mem_span_range_iff_exists_fun` gives the coefficients.

## Points and the characteristic map

`vectorPoints_comp_characteristicMapOf` composes the point of the Lie scheme
defined by \(\xi\) with `characteristicMapOf p e`. The result is the
spectrum of \(\mathrm{ev}_\xi\circ j\), by functoriality of `algSpec`. Since
`algSpec` is fully faithful, two algebra maps with the same spectrum
coincide (`algSpec_map_injective`). Likewise, an endomorphism whose spectrum
is the identity is the identity (`algHom_eq_id_of_algSpec`).

## The section through a slice point

Fix \(c\colon\{1,\dots,n\}\to C\) with \(\psi\circ\mathrm{aeval}_c=\mathrm{id}\)
on \(k[X_1,\dots,X_n]\) (hypothesis `hψτ`). Let
\(\xi_c=\)`slicePoint p v C c` be the slice point over \(C\) with these
coordinates. `slicePoint_fixed` shows that every slice point
\(\xi_b=x^-+\sum b_jv_j\) over \(A\) is the image of \(\xi_c\) under
\(\mathrm{ev}_{\xi_b}\circ j\). Indeed,
\(\mathrm{ev}_{\xi_b}\circ j=\mathrm{aeval}_b\circ\psi\) and
\(\xi_c\) is the image of \(\xi_S\) along \(\mathrm{aeval}_c\). So the image
of \(\xi_c\) is the image of \(\xi_S\) under change of coefficients along
\(\mathrm{aeval}_b\circ\psi\circ\mathrm{aeval}_c=\mathrm{aeval}_b\), which is
\(\xi_b\). The computation uses `aeval_slicePoint` and the composition law
`lieKernelMapLinear_comp'`. Conversely, such an
image is a slice point by `map_slicePoint`. Hence
`inKostantSlice_iff_of_coordinates` says that \(\xi\) lies in the slice exactly when
\(\xi\) is the image of \(\xi_c\) under \(\mathrm{ev}_\xi\circ j\).

Now assume in addition that \(\mathrm{ev}_{\xi_c}\circ j=\mathrm{id}_C\)
(hypothesis `hid`). `isKostantSection_of_coordinates` shows that the point
\(\epsilon\) of the Lie scheme defined by \(\xi_c\) is a Kostant section of
`characteristicMapOf p e`. Composed with the characteristic map,
\(\epsilon\) is the spectrum of \(\mathrm{ev}_{\xi_c}\circ j=\mathrm{id}\),
which is the section equation. For a point \(\xi\) over \(A\), the morphism
\(\epsilon\circ\chi\circ\xi\) is the point defined by the image of
\(\xi_c\) under \(\mathrm{ev}_\xi\circ j\), by `Lie.vectorPoints_naturality`.
Points of the Lie scheme correspond bijectively to vectors
(`Lie.vectorPoints`), so the fixed point condition of `IsKostantSection`
becomes the criterion of `inKostantSlice_iff_of_coordinates`.

## Inverting the restriction

For a bijective algebra map \(\psi\colon C\to k[X_1,\dots,X_n]\), put
\(c_i=\psi^{-1}(X_i)\). Then \(\psi\circ\mathrm{aeval}_c\) fixes each
variable, so it is the identity (`comp_aeval_symm_X`). Injectivity of
\(\psi\) turns this into \(\mathrm{aeval}_c\circ\psi=\mathrm{id}_C\)
(`aeval_symm_X_comp`). The first identity is `hψτ`. Composed with
`evaluation_slicePoint`, the second gives `hid`. So the slice point with
coordinates \(\psi^{-1}(X_i)\) defines a Kostant section, and
`IsKostantSection.unique` gives uniqueness
(`existsUnique_isKostantSection_of_slice_bijective`).

`existsUnique_isKostantSection_of_bijective` unpacks `IsCharacteristicMap p χ`
into a restriction isomorphism \(e\) with \(\chi=\)`characteristicMapOf p e`.
The bijectivity of \(\psi\) is the composite of the assumed bijection on
adjoint invariants with the bijection \(e^{-1}\).

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.2, p. 9, Lemma 1.2.1 and (1.2.2),
`ngo-2010-fundamental-lemma-published`. Ngô states that restricting the
characteristic map to \(x^-+\mathfrak g^{x^+}\) is an isomorphism onto
\(\mathfrak c\), and calls its inverse the Kostant section. Once the
restriction of invariant functions to the slice is known to be bijective,
the argument here constructs the inverse morphism and identifies the fixed
locus of \(\epsilon\circ\chi\) over every test algebra with the slice.
