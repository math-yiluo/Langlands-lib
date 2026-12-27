# Identity and inverse on the regular domains of prescribed integrals

For the unit lift, `MeromorphicFamily.unitFamily` is the identity on
smooth induction at every parameter. Its regular domain is the whole
complex dual. In the compact picture, flat transport to a parameter and
back cancels, so both the Hilbert and the smooth scalar tests are constant.
The identity is continuous in the smooth topology.

`IntegralData.normalizes_unit` uses transitivity of meromorphic agreement
to replace any normalized family acting by the identity on its regular
domain with this everywhere regular family. Conversely, for a unitary
source representation, `unit_op` uses uniqueness to identify every
normalized realization with the identity at each of its regular points.

Fix a root spectrum \(D\), Cartan-paired root bases \(B\) and a nonzero
scale \(r\in\mathbb R_{\geq 0}\) for the root volumes. Assume
`D.TraceAxes` and `D.WallTests B r σ` for an irreducible unitary
representation \(\sigma\). Then `RootSpectrum.normalizes_unit`
applies this argument to the smooth normalization for the base chamber.
The same chamber occurs twice, so the product over crossings is one.
The prescribed measure equals a positive multiple of the unit lift's
root volume at scale \(r\). On a nonempty open subset of the complex
dual, the prescribed scalar times that multiple must equal one.

For lifts \(a:S\to P\) and \(b:P\to S\), `IntegralData.InverseLaw`
asserts existence of both normalized realizations and the equality
\[
 B(a t)(A(t)F)=F
\]
of section values for every choice of realizations whenever \(t\) is
regular for \(A\) and \(a t\) for \(B\). `InverseLaw.imaginary` gives
the equality for all purely imaginary \(t\). This is the composite
in the indicated order, with \(B\) based at the transported representation.

`ProductLaw.inverseLaw` substitutes `unitFamily` as the direct term of
the product, which removes any third regularity requirement.
`RootSpectrum.inverseLaw` takes compact representatives and a right defect
\(e\) from the composite to the unit lift. It applies `productLaw` with
the root volume and constant multiplier one at the unit. In addition to
the same hypotheses on \(D,B,r,\sigma\), it uses entire unit-valued
functions \(f:S.\mathrm{ComplexDual}\to\mathbb C^\times\) and
\(g:P.\mathrm{ComplexDual}\to\mathbb C^\times\). Their complex values
must be holomorphic on their respective **whole** complex duals.
The equality \(f(t)g(a t)=e.\mathrm{scalar}\) is required for every
complex \(t\) at \(S\).

Each of the two measures must equal a positive multiple of the
corresponding root volume at the same nonzero scale \(r\). The second
volume uses the exact composite lift as target label. For each integral,
on a nonempty open set of its own source parameters, its prescribed
scalar times its measure multiple must equal the corresponding root
multiplier times \(f\) or \(g\), respectively. These are the two
`IntegralData.Matches` hypotheses.
