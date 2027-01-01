# Twisted tempered characters over a nonarchimedean local field

The theorem `TraceCriterion.characters` proves `Characters` from
`TemperedTraceInputs` by applying [`characterReduction`](CharacterReductionProof.md)
to two results.

* [`semisimpleSpecialization`](SemisimpleSpecializationProof.md) gives a point
  with semisimple adjoint differential in the closure of each twisted
  conjugacy orbit.
* [`admissibleLocalDensity`](AdmissibleLocalDensityProof.md) represents an
  equivariant distribution satisfying the convolution kernel condition by an
  integrable density on a neighborhood of each such point.

For a tempered representation the reduction uses a compact open subgroup
$K$ fixing a finite set of generators. If $f*1_{gK}=0$ for every $g$, the
operator of $f$ kills the translates of these generators, so the twisted
trace vanishes on $f$. This gives the convolution condition. The trace
pullback identity gives equivariance. Given $p$, choose a semisimple point
in its orbit closure by the first result. The orbit of $p$ meets the open
neighborhood of that point supplied by the second result. Transport along
twisted conjugation gives a density near $p$. Gluing these local densities
gives a measurable locally integrable density $d$ for the trace.

Write $C_x$ for twisted conjugation by $x$. For each $x$, uniqueness of
densities gives $d(C_x(y))=\omega(x)d(y)$ for almost every $y$. To obtain one
representative for all $x$, the reduction takes $\Theta(y)$ to be the unique
$c$ satisfying $d(C_x(y))=\omega(x)c$ for almost every $x$, or zero if no
such $c$ exists. Interchanging the almost-everywhere quantifiers shows that
$\Theta=d$ almost everywhere. Left invariance of Haar measure and
$C_{gx}=C_x\circ C_g$ transport the defining condition from $(y,c)$ to
$(C_g(y),\omega(g)c)$ and back. This gives pointwise covariance, in
particular on the regular set. For every Schwartz–Bruhat test $f$, compact
support and continuity give integrability of $fd$. Replacing it by the
almost-everywhere equal $\Theta f$ preserves integrability and the trace
integral with the given Haar measure.
