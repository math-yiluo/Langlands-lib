# From the local inputs to the rational orbital quotient

The theorem `TraceCriterion.reduction` proves `TraceCriterion.Reduction`.
The regular orbital forms used in `TemperedTraceStatement` have neutral
stabilizers. The characters, Weyl integral and elliptic pairing in the
hypotheses use full stabilizers. The proof keeps this distinction even
when the character is nontrivial on the component group.

## Comparing measures

For a strongly regular point \(p\) let \(n_p\) be the index of the
rational points of the neutral centralizer in the full rational
stabilizer. The coset space is finite by the measure data and contains
the identity coset. Hence \(n_p\) is positive. The formula
`Source.inv_index_mul_normalized` applied to `centralizerIndex` gives
\[
        n_p^{-1}\,O_p(f)=I_p(f),
\]
where \(O_p\) is `normalized` and \(I_p\) is `fullIntegral`.
`normalized_zero_iff` cancels the scalar.

## From orbits to traces

Use `Characters` to write the trace as the integral of \(\Theta f\).
At \(p\) with \(\Theta(p)\ne0\), the covariance law applied to the
stabilizer implies \(\omega=1\) on it. On every coset represented by
\(x\) the ordinary orbit integrand is therefore
\(\Theta(p)\omega(x)f(C_x(p))\). When \(\Theta(p)=0\), covariance
makes the ordinary orbit integrand zero everywhere on the orbit.
This also covers the case in which the weighted integrand is zero
by definition. Integrating this identity gives `character_orbit`.
Now `trace_zero` applies `Weyl` to the integrable product.

## From traces to orbits

Suppose every tempered trace vanishes on \(f\). For elliptic \(p\),
choose a compact open neighbourhood \(V\) inside the constancy
neighbourhood supplied by `EllipticPairing`. The proof first intersects
the latter with the interior of a compact neighbourhood and then
shrinks to a clopen neighbourhood. The spectral integral for \(V\)
vanishes pointwise in the spectral parameter. Thus
\[
              \mathrm{vol}(V)\,c(p)\,I_p(f)=0.
\]
Haar volume is positive and finite here, and \(c(p)>0\). This proves
`elliptic_zero` after comparison of measures.

At a nonelliptic point, if the character is nontrivial on the stabilizer
then \(I_p\) vanishes by definition. Otherwise `EllipticLevi` realizes
the point as the image of an elliptic regular row \(q\) in a Levi.
`parabolicTest` forms the compact smooth constant term and `Induction`
shows that all its tempered traces vanish. Apply `elliptic_zero` at
\(q\). The neutral orbital evaluation formula
`SourceRestriction.evaluation`, with `leviJacobian`, `leviDiscriminant`
and `parabolicOrbit`, identifies this value with \(O_p(f)\).
This gives `orbital_zero`.

## Imaginary twists

`of_kernel` uses only the resulting kernel equivalence. In the lattice
coordinates \(e\), `imaginaryTrace_eq_heightMultiply` expresses the
trace at \(s\) as the ordinary twisted trace after multiplication by
the phase at each height. By the orbital multiplier law, this preserves
the common orbital kernel. Hence `Submodule.liftQ` defines the desired
linear maps. For a representative \(f\), `heightMultiply_expansion`
expresses the new trace as a finite sum of continuous phase functions
times fixed traces. At \(s=0\) all phases equal one, so the reverse
kernel implication gives separation. Surjectivity of the quotient map
proves uniqueness. This argument needs no further consequence of the
full lattice assumption.
