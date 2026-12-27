# The MW orbital pairing on almost compact tests

`RealCutoffScalingStatement` compares the pairing of
`RealCutoffPairingStatement` with the normalization in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.2.4, p. 34 and V.1.3, p. 474. It uses the almost compact
test space of V.1.2, pp. 468–469, with the topology induced by all height
cutoffs.

## Data and hypotheses

Take a real `LeviChart` \(D\) with twists \(\theta,\tau\) on affine
group schemes \(G,M\) locally of finite type over \(\mathbb R\), with
the indicated smooth manifold structures on their real points. Use the
Trace Formula data `RealJData` \(X\) and a continuous character \(w\) of
\(G(\mathbb R)\) with restriction `leviCharacter D w`. An `OrbitalDatum`
\(t\) consists of a Levi point \(p_t\), a Haar measure \(dm_t\) on the
Levi and quotient measure data with Haar measure \(dh_t\) on the chosen
neutral centralizer. Write \(O_t\) for the corresponding `orbitalForm`.
Assume integrability of the defining weighted orbits against all compact
smooth Levi tests. Assume locally closed twisted classes on the Levi and
that conjugation transports the chosen neutral centralizers by topological
group isomorphisms, with each neutral centralizer of finite index in the
full one.

The height \(H=\texttt{realHeight}\ \chi\ v\) is given by logarithms of
absolute values of \(\theta\)-invariant rational characters with a shift
\(v\). Both \(H\) and \(K=H\circ D.\mathrm{point}\) are assumed smooth.
The remaining hypotheses are those of `RealCutoffPairingStatement` from
the Trace Formula construction. They are `ElementLaws` for the elementwise
integrals, `ModifiedConvergence` for the modified perturbation sums,
`OrbitalHeightStatement` for height invariance and the multiplier laws,
and `PerturbationContinuityStatement` for continuity of the limits on
compact tests. In particular the comparison is conditional on these
analytic inputs.

## Change of generators

In the span \(D_{\rm orb}\) of the \(O_t\), set
\(I_t=d_M(p_t)O_t\), where \(d_M\) is `realDiscriminantRoot` for \(\tau\).
The projected support \(S_\delta=K(\operatorname{supp}\delta)\) of each
form in the span is finite. There is a linear automorphism \(e\) sending
\(O_t\) to \(I_t\) and preserving \(S_\delta\) for every \(\delta\).
Here support is `orbitalTestSupport` on the Levi tests.

For generators \(u_t\), consider complex bilinear pairings between
\(D_{\rm orb}\otimes\mathrm{Mes}(M(\mathbb R))^*\) and
\(C^\infty_{\rm ac}(G(\mathbb R))\otimes\mathrm{Mes}(G(\mathbb R))\)
with the following properties.

* At fixed distribution and measure coordinates the form is continuous
  in the almost compact test.
* On \(u_t\otimes dm_t^*\) against a compact test \(f\otimes dg\), the
  value is `weightedJ` for \(X,w,p_t,dg,dh_t,f\).
* For \(\delta\) and any measure coordinates the value on \(f\) is the
  value on the compact test \((b\circ H)f\) whenever \(b\) is smooth,
  compactly supported and one near \(S_\delta\).

A pairing satisfies these conditions for \(O_t\) if and only if its
precomposition by \(e^{-1}\otimes 1\) satisfies them for \(I_t\).
Exactly one pairing satisfies them for \(I_t\). The preservation of
projected support is what keeps the same class of admissible cutoffs
after changing generators.
