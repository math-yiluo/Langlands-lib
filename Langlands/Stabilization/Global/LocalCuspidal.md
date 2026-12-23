# Common cuspidal traces of bounded Hecke type

Arthur, *The endoscopic classification of representations*, §3.5,
pp. 158–159, separates the summands supported on a single Levi. He
uses trace Paley–Wiener, independence on the elliptic set and a section
of preassigned Hecke type to isolate outer automorphism orbits in a
common cuspidal function just before (3.5.8).

`LocalFamily.Expansion.Rows.CuspidalImage` specifies the local input for
one Levi $m$. It consists of a Hecke bound and a vector space of
functions on reference orbits supported over $m$. Each function must
come from one compatible family within the bound, simultaneously on the
reference traces over $m$ and on all occurrences in the expansion.
`Separates` asks for such an image at each orbit $o$, containing a
function nonzero there. For any other orbit in its support there must
be a pointwise multiplier preserving the space and distinguishing the
two orbits. The image and initial function can depend on $o$.

`LocalCuspidalStatement` is a finite interpolation consequence of these
hypotheses and `OperatorTraceLinearityStatement`. For each orbit there
is one bound under which, on any finite set of orbits, the common
values can be chosen to equal an arbitrary scalar at that orbit and
zero elsewhere. This yields arbitrary finite interpolation on one
reference coordinate (`Interpolates`) and the bounded sections for
finite lists of occurrences (`Sections`). The latter can use a
singleton as the set of orbits retained. The existence of the cuspidal
images and separating multipliers is an explicit harmonic analysis
hypothesis. No interpolation on an infinite list is asserted.
