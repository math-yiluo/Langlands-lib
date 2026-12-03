# Coordinate inclusion of the central Steinberg pushouts

The setting is a field \(F\), an abelian coefficient group \(A\) with \(a^n=1\) for every \(a\in A\), and a natural number \(n\) nonzero in \(F\). This hypothesis supplies the canonical power lifts of root elements in the ambient pushout, which are used to transport the root generators of the smaller Steinberg group along a coordinate inclusion. The kernels of both Steinberg projections, in the smaller and in the ambient rank, are assumed central, with coefficient homomorphisms \(\rho\) and \(\rho'\) to \(A\).

The map from the smaller Steinberg group to the ambient pushout
agrees with the prescribed coefficient map \(\rho\) on the kernel under
two further hypotheses: the torus-defect quotient projection of the
smaller rank is injective, and the two coefficient maps agree on the
torus defect of every root of the smaller system at every pair of field
units. Injectivity identifies the projection kernel with the normal
closure of the universal torus defects; this is the presentation of
Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Theorem 8(b), printed pp. 43–45 (PDF pp. 56–58), and it is supplied as a hypothesis here. The subgroup on which the
two kernel maps agree is normal because the kernel is central, so
agreement on the defects gives agreement on the whole kernel.
[DOI 10.1090/ulect/066](https://doi.org/10.1090/ulect/066)

`coordinatePushoutMapData` uses the coefficient of the image of the
normalized section as a cochain. It is a cochain comparison of the
section-coordinate pushouts over the coordinate inclusion of special
linear groups: the factor-set equation gives a map from the smaller
pushout to the ambient pushout which fixes the coefficients
(`coordinatePushoutMapData_injective`) and identifies the smaller cover
with the full preimage of the coordinate subgroup
(`coordinatePushoutMapData_range`).

This is a derived extension-level restriction. The exact equality of
normalized general-linear cocycles under restriction is Banks, Levy and
Sepanski, *Block-compatible metaplectic cocycles*, §3, Corollary 9,
printed pp. 154–155 (PDF pp. 24–25); that equality is not asserted in
this file.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

`coordinatePushoutMapDataOfDefects` uses only the equality of torus-defect values for the two finite-coefficient pushouts. The ratio of the two kernel characters has trivial torus-defect values, so the finite-exponent kernel character theorem makes the ratio trivial on the entire kernel. The descent then gives the coordinate inclusion with the prescribed coefficient map.
