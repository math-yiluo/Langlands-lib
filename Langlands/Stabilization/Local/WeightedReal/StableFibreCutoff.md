# Regular sums on fibres of the real derived quotient

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.1.10 (5), p. 215, vanishing of stable regular integrals
is tested on each fibre of the projection to the quotient by the derived
group. V.2.1 (6), pp. 496–497 applies this fact in the central reduction.
`StableFibreCutoffStatement` describes the fibre property in a real chart
and gives smooth cutoffs respecting it.

For a geometrically inner twist \(\alpha\) of a connected reductive real
group, put \(N=d(H(\mathbb R))\) for the real points of the derived
subgroup. Two geometrically twisted conjugate real points have the same
image modulo \(N\). Indeed, the cocentre quotient is commutative and the
twist acts trivially on it after base change. Equality of images descends
to the real field and the rational kernel is \(N\).

For each fibre \(Nx\) and disjoint compact set \(K\), `IsFibreCutoff`
specifies a smooth real function with values in \([0,1]\) constant on
all fibres, one near each point of \(Nx\) and zero near each point of
\(K\). Its existence follows from smooth character separation of derived
cosets and compactness. The cutoff itself need not have compact support.

For a smooth complex multiplier \(m\) constant on the fibres, a regular
point \(p\) and any transversal \(T\) of rational orbits in its geometric
class, the statement gives
\[
 \sum_{q\in T} O_q(mf) = m(p)\sum_{q\in T} O_q(f).
\]
Here \(O_q\) is `realSourceForm` in the source measures, with the full
rational stabilizer and no discriminant factor. The Endoscopy programme's
`Transfer.Archimedean.OrbitalStatement` enters as an explicit convergence
premise. The formula holds for the specified source character. Its stable
application uses the trivial character and compatible measures on a
quasi-split inner form. No choice of transversal is imposed.
