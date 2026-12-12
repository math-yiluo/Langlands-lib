# Elliptic Weyl integration on the central quotient of a cover

`kpEllipticWindowWeyl` derives an elliptic integration formula from
`KPWeylIntegrationFormulaStatement` in the same local cover setting. Let
$\chi$ be a genuine class function supported over the regular elliptic set,
$f$ an anti-genuine measurable function and $W$ the determinant window.
Assume $\chi 1_W f$ is integrable. Let $\mu_Q$ be the image on the central
quotient of ambient Haar measure restricted to $W$.

For a lifted elliptic torus, `kpEllipticTorusAverage` has value
$$
 \frac{|D(t)|}{|W(T)|}\chi(t) \int_{E/Z} f(xtx^{-1})\,d\mu_Q(xZ)
$$
at good regular elements and zero elsewhere. Here the discriminant and rational
Weyl group are those of the underlying linear group. If these expressions
are the pullbacks of measurable functions on the lifted elliptic torus quotients,
the integral of $\chi 1_W f$ is the sum of their normalized integrals against
arbitrary Haar measures there. The statement assumes the descent and uses total
Bochner integrals for the averages.

The proof uses the form of Weyl integration in Flicker–Kazhdan, *Metaplectic
correspondence*, (14.1), through the stated hypothesis. The window preserves
anti-genuineness since it depends only on the projection. Every regular element
in a torus determines that torus as its centralizer, by
`WeylTorus.glCentralizer_eq_of_regularPoint`. Thus on a nonelliptic torus the
class function vanishes at every contributing element, and pulling it out of
the orbital integral gives a zero term. This restricts the sum to elliptic tori.

The central quotient window measure is Haar and inversion invariant by
`isHaarMeasure_map_kpDeterminantWindow` and `kpCentralQuotient_haar_isMulRightInvariant`.
Every lifted torus is closed and contains the ambient center. In the elliptic
case its quotient by that center is compact by
`compactSpace_ellipticTorusLift_centralQuotient`. Applying
`integral_kpWindowWeylTerm` to each such torus gives the asserted normalization,
as in the elliptic inner product of Flicker–Kazhdan §24.
