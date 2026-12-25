# Strongly regular evaluations on a real K-space

`kRealRegular` proves `KRealRegularStatement`. This supplies a property of
the regular generators used in the passage to geometric distributions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.3, pp. 474–475, and V.1.11, pp. 489–490.

## Continuity

Fix a component, a regular point \(p\) and a compact set \(Q\) of test
support (the fixed-support stage of the test space). Choose a smooth
compactly supported function \(b\) equal to one near \(Q\), using local
compactness to put \(Q\) in the interior of a larger compact set. Write
\(w_p(f)\) for the weighted twisted orbital integrand `weightedOrbit` on
the quotient by the centralizer and \(a_p\) for the product of the
discriminant root and the centralizer index in `ArchIntegrals.source`.
The estimate in `stage_bound` is
\[
 \left|a_p\int w_p(f)\,d\nu_p\right|
 \le |a_p|\left(\int |w_p(b)|\,d\nu_p\right)
        \|f\|_{Q,0},
\]
where \(\|f\|_{Q,0}\) is the order-zero derivative seminorm on \(Q\). It is
proved pointwise on the quotient. If the character \(\omega\) is not
trivial on the centralizer, `weightedOrbit` is zero and there is nothing
to prove. Otherwise, at an orbit point in \(Q\), use the order-zero
derivative bound and \(b=1\); outside \(Q\), the value of \(f\) vanishes
since its support lies in \(Q\). The source convergence hypothesis applied
to \(b\) gives the integrable majorant.

The order-zero seminorm is continuous for the topology of each
fixed-support stage, which is induced by the word derivatives. The
estimate gives convergence to zero at the origin there, hence continuity
by additivity. The final topology of tests (`continuous_iff` of the test
space) and the quotient topology of invariant tests (`continuous_iff` of
the component orbital data) give continuity of the component evaluation
in `continuous_component`. The product description `KOrbital.equiv` and
the formula `KOrbital.eval` give continuity on the K-space quotient.
Uniqueness of the continuous realization holds because a continuous
linear map is determined by its underlying linear map.

## Support and geometric membership

`KOrbital.eval_proj` expresses the evaluation of a projected test through
the component source orbital integral. If the support of the test misses
the rational twisted orbit `kRegularOrbit`, every value of the integrand
is zero, so the integral vanishes by `ArchIntegrals.orbital_zero`. This is
support on the rational orbit. The orbit lies in the orbit union over the
single point \(\langle i, p\rangle\), which gives the finite-union
condition of `geometric`.

To locate the orbit in the stable semisimple fibre (`regular_locus`),
`transport_refl` derives the identity transport on one component from the
composition laws of the K-space maps: the transport along the identity
fixes every point and the shift on the diagonal is one. For an orbit
point \(y = x^{-1} p\,\theta(x)\), conjugation transports the regularity
witness of \(p\), so \(y\) is twisted semisimple. The inverse constant
point of \(x\) witnesses the conjugacy of \(p\) and \(y\) in the K-space,
so \(y\) lies in `stableClass`. The unit element is the unipotent part
required by `overSemisimple`. Hence the orbit lies in `locus`, and
monotonicity of support gives membership in `geomOver` of the stable
class.

## Measured pairing and span

In the measured pairing, the local pairing of \(\delta \otimes m\) with
the measured test is \(m(v)\,\delta\) evaluated at the test coordinate,
where \(v\) is the vector of the chosen component measures; this equals
\(m(v)\) times the regular value. Finally each generator of
`kRegularSpan C R` lies in the summand `atClass` of its own index, so the
span lies in the supremum over \(R\).
