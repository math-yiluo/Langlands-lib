# Normalization on an initial chamber

The standard operators of AGIKMS, Theorem 6.5.1, are multiplied by
meromorphic scalars. Suppose a scalar is presented on the unramified
character family as $a/d$ with $a$ and $d$ regular. An initial region
for the integral may contain zeros of $d$.

`Series.EntireTwists.meets` assumes the mixed family meets an open
region and $d$ is nonzero at some point of the family. The pullback
of the region is open by continuity of the family. If $d$ vanished on
this preimage, its entire pullback would vanish everywhere by the
identity theorem on the mixed parameter space. Thus the preimage has
a point where $d$ is nonzero, and continuity supplies a neighborhood.

`Series.WeylChange.fromOpen` starts with full domain and rationality
on such an open region, restricts to the nonzero locus there, and
applies `IntegralData.ofFull`. The associated lemmas identify the
Weyl change, the quotient measure and the scalar. On the new initial
set, `fromOpen_integral` evaluates the operator as $a/d$ times the
standard Weyl integral followed by the inducing identification. This
construction makes no claim about cancellation at the marked point.
