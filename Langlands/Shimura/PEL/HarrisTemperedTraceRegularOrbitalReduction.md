# Norm-one character density and regular orbital integrals

Kottwitz uses determination by tempered traces in the proof of Lemma 3.1 to
replace a pseudo-coefficient by a discrete-series matrix coefficient with the
same tempered traces. Bouaziz, Corollary 3.3.2(c), gives the weak density of the
span of tempered characters among invariant distributions on a real reductive
group in Harish-Chandra's class. [Kottwitz, p. 659](https://doi.org/10.1007/BF02100620),
[Bouaziz, §1.2 and p. 582](https://www.numdam.org/item/10.24033/asens.1701.pdf).

## Density premise on the norm-one group

Write \(G\) for the real Harris similitude group and \(G_1\) for its subgroup
with \(|\nu|=1\). The definition of \(G_1\) includes points of multiplier \(-1\)
when they exist. A test in `TestFunction σ χ` is covariant by \(\chi\) on the
positive split centre and has compact support upon restriction to \(G_1\).

`HarrisNormOneTemperedOrbitalDensityStatement` expresses the density input in
the Library's test and representation spaces. For each regular semisimple
\(\gamma\) and each `OrbitalMeasures` datum, it places the function
\[
f\longmapsto
\int_{(G_1)_\gamma\backslash G_1}
   f(x^{-1}\operatorname{normalized}(\gamma)x)\,d\dot x
\]
in the pointwise closure of the complex span of tempered trace functions on
`TestFunction σ χ`. Each generator is the `RealRepresentation.HasTrace`
function of a representation with central character \(\xi\) whose restriction
to the positive split centre is \(\chi^{-1}\). The premise allows every \(\xi\)
with this restriction. Its trace and orbital integrals use the Haar measure
and compatible quotient measure supplied to the statement.

The density premise is an adaptation of Bouaziz's corollary to the
\(G_1\)-restrictions of split-centre covariant tests. Such an application
requires the comparison of the real reductive group, its tempered
representations and character distributions, and its regular orbital
integrals with these Library objects. The premise states the resulting
pointwise approximation used in the implication below.

## Reduction for a fully centrally covariant test

`harrisTemperedTraceRegularOrbitalReduction` proves
`HarrisTemperedTraceRegularOrbitalReductionStatement`. A nonzero centrally
covariant test gives a continuous central character by evaluating
\(f(zg_0)/f(g_0)\) at a point \(g_0\) with \(f(g_0)\ne0\).
The zero test has zero orbital integral by the integral of the zero function.

If a trace generator has \(\xi=\chi^{-1}\), uniqueness of the operator trace
value gives zero from the trace hypothesis. If \(\xi\ne\chi^{-1}\), the
positive split-centre decomposition of central points produces a central
\(z\in G_1\) with \(\xi(z)\chi(z)\ne1\). Haar invariance under translation by
\(z\) and central covariance give \(T=\chi(z)\xi(z)T\) for the integrated
operator \(T\). Thus \(T=0\) and the generator again vanishes on \(f\).

The kernel of evaluation at \(f\) is a closed submodule for pointwise
convergence. It contains the span of the trace generators, so the density
premise gives vanishing of the orbital integral on the restriction to \(G_1\).
The multiplier-level test `orbitalTest D γ f.toFun` is this restriction
multiplied by \(\chi(\operatorname{scalarCentral}(\operatorname{scale}(\gamma)))\).
Evaluating on quotient representatives and applying scalar linearity of the
integral now gives `HarrisTemperedTraceRegularOrbitalStatement` from the
density premise.
