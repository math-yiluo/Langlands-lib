# Orbital measures on an ordinary slice

This construction relates the ratios of Arthur, *A stable trace
formula I. General expansions*, §1 (1.4), to the ordinary component
orbits and Jordan bases of *A stable trace formula II. Global descent
formulas*, §1, pp. 11–16. It is local at the given finite set of places.

Let \(J\) be a slice with chosen semisimple point \(\sigma\) and
inclusion \(\iota\). For an ambient orbital class \(a\),
`LocalOrbitalMatch` specifies a point \(y\) in the descendant height
domain with unipotent orbital label \(b\) modulo the prescribed centre.
It gives invariant quotient measures \(m,n\) at \(\sigma\iota(y),y\)
with orbital ratios \(c,r\) for the respective bases. These ratios
include representation of the classes and integrability on the test
spaces. The local input for matching is
\[
  I_m(f)=z I_n(t)
\]
for every pair whose normalized ordinary regular orbital integrals
agree as germs. No rational lift of either class is needed.

For each ambient test choose a descendant test with the same germ.
Substituting the orbital ratios gives
\[
   \frac{c}{zr} A_a=R_b
\]
where \(R_b\) denotes the transport of the unipotent form. With
conjugation compatibility, independence on local component orbits
forces both the scale and the orbit of \(b\) to be independent of
the matching data. In an assembly realizing the normalized block
the form at \(a\) is \(R_b\), and `assembled` proves that the same
measure \(m\) has ratio \(zr\).

`LineSlice.of_measures` allows a family of different descendants.
At one slice per represented block assume `TestSpan` and one measured
match per orbital class, with \(c=zr\) for members of regular stable
classes. On overlapping slices require every unipotent coordinate of
either slice to have a partner on the other giving equal evaluations
on tests matched to a common ambient test. This gives both inclusions
of the transported sets. The span criterion and the formula for
\(c/(zr)\) then give `OrbitalLines`, so the family admits a common
ordinary Jordan basis after a unique rescaling supported on the
covered orbital labels and fixing the regular labels. The test and
measure conditions are hypotheses of this implication.
