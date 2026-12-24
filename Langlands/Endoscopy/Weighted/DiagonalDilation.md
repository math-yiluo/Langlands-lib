# Transition factor and monodromy of diagonal sections

Let \(E\) be the fraction field of the twisted chart of a diagonal pencil
and let \(L\) be an extension of \(E\). Write \(t\) for the image of the
chart parameter in \(E\). The function `dilationFactor` gives the element
\(t^m\) of \(E\), which is nonzero since the parameter is nonzero and
the map into the fraction field is injective.

Suppose the section for generator \(i\) has degree \(m d_i\), where
\(d_i\) is the degree of the generator. Embed the split chart ring into
\(E\) via `otherChart` and then into \(L\). In this common field,
`glues_iff_otherChart` applied to the reversed gluing relation gives

\[
    x_{i,\mathrm{twisted}} = x_{i,\mathrm{split}}\, t^{m d_i}.
\]

Consequently the twisted invariant point is the dilation of the split
one by the image of \(t^m\) in \(L\). The proof of `genericPoint_dilation`
checks this on the generators, using \(t^{m d_i} = (t^m)^{d_i}\).

For `monodromy_of_sections`, assume that \(L/E\) is Galois with \(L\)
separably closed, the root index set is finite, and the ambient Weyl
order is invertible in the constant field. The bounds \(1<n\) and
\(2<[K:k]\) ensure that the auxiliary point is free. If the split
components have the prescribed coordinates of an `AuxiliaryValue`
there, `monodromy_of_coordinates` gives elliptic monodromy in the split
chart. Here `otherChart_fraction` identifies \(E\) as a fraction field
of that chart as well, and `otherChart_constant` gives compatibility
with the constant field. The image of \(t^m\) is fixed by every element
of \(\operatorname{Gal}(L/E)\), so `EllipticMonodromy.dilate` carries
this conclusion to the twisted chart.
