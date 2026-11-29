# The origin in the fibre of the affine power map

Let \(k\) be a field and \(n\) a natural number. The object
`affinePowerOriginFibre` is the scheme-theoretic fibre over the origin
of the affine power map \(x\mapsto x^n\) of the affine line over
\(k\): the pullback of the power map along the rational origin. Its
inclusion into the source affine line is a closed immersion. These
constructions are made for every \(n\).

Assume from now on that \(n>0\). The fibre is then finite over \(k\).
The power map fixes the rational origin, so the origin gives a section
`affinePowerOriginSection` of the structure map of the fibre. The
section is a closed immersion and is surjective on points. Indeed, an
affine point above the origin lies outside the punctured open, since
the power map preserves that open. The fibre embeds into the source
affine line, so each of its points comes from the rational origin.

For \(n>0\) this gives a finite universal homeomorphism from the
origin to the fibre. It allows the closed fibre of the power map in
the Kummer cleanliness calculation to be read using the original
origin by topological invariance. This is a geometric input for
Laumon 1987, Lemme (1.4.3.1), p. 150, where the Kummer powers have
positive order.
