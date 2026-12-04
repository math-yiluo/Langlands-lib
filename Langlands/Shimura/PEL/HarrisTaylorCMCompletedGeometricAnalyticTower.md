# Completed geometric analytic CM levels with absolute Galois action

Let \(v\) be a finite place of the CM field \(F\) and \(p_v\) its residue
characteristic. The arithmetic completion \(F_v\) has its canonical finite
\(\mathbb Q_{p_v}\)-algebra structure. `cmCompletionSpectralNorm` uses
the spectral norm extending the usual \(p_v\)-adic norm. The extension
is nontrivially normed, ultrametric and complete, giving the bundled
analytic field `cmCompletionSpectralField`.

The CM representability premise supplies a smooth projective scheme
at each small level. `cmCompletionSpectralAnalyticTower` base changes
these schemes to \(F_v\) and analytifies the levels and their transporter
maps with that norm. `cmCompletionSpectralHausdorffTower` uses the
saturation equivalence to view the same separated analytifications
as objects of the compatible Hausdorff analytic category.
`cmCompletedGeometricAnalyticTower` extends scalars along the isometric
embedding \(F_v\to\widehat{\overline{F_v}}\). The local absolute Galois
group with its Krull topology acts continuously by the completed
semilinear coefficient automorphisms. The level maps are equivariant.

At a fixed level, `cmCompletedGeometricSmoothCohomology` restricts the
input analytic étale sheaf to Hausdorff tests, applies the inverse image
for the completed scalar extension and takes its smooth cohomology on
the twisted compact-probe quasi-étale site. The compact lift system at
that level requires finite equivariant refinements. The resulting
functor takes values in smooth representations of the absolute Galois
group of \(F_v\). The field and group have carriers in universe zero.
The sheaf and cohomology modules have carriers in universe one and use
the lifted copy of the input coefficient ring.

`cmCompletedGeometricHarrisSmoothCohomology` applies the functor to the
entire system of Harris torsion coefficients, using the relative dual
scheme and coarse rigidity premises that enter the algebraic coefficients.
The coefficient ring is `HarrisCoefficientIntegers K p` for a rational
finite place \(p\). The system is reduced modulo the powers of its residue
characteristic \(\ell\) (`harrisCoefficientPrime p`), and the construction
keeps the original reduction maps. Comparing the
twisted compact-probe cohomology with Berkovich's equivariant cohomology
requires a comparison of sheaf categories compatible with smooth global
sections. Comparison with algebraic étale cohomology of the geometric fiber
is a separate theorem.

The completed coefficient action follows Berkovich, *Étale equivariant
sheaves on \(p\)-adic analytic spaces* (unfinished manuscript, 1996),
Examples 1.1.1(i) and 1.2.1(ii), pp. 2 and 4. Section 1.2, pp. 3–5,
gives the inverse image and smooth cohomology constructions. Harris,
*Galois properties of cohomological automorphic forms on GL(n)* (1999),
Proposition 4.4, pp. 309–310, uses the geometric fiber over an algebraic
closure, with the field convention in Harris (1997), §2, pp. 89–90.
The torsion coefficient system is the one used on p. 311 of Harris
(1999).
