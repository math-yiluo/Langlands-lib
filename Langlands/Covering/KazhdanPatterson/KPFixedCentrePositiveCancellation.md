# Positive paired cancellation for discrete representations

`KPTraceCoverData.HasPositivePairedCancellation` is an internal condition
on a family of subspaces and a pair of finite places $b,w$. A family of
copies from these subspaces has the prescribed central action. Three sets
of indices specify failures of the finite-place lift exactly at $b$, at
$w$, and at both, respectively. A chosen member of each single set gives
the reference isotypic character at the opposite place. For some local
splittings and Haar measures, `HasKPPositivePairedTrace` holds on the two
elliptic power loci. The definition allows repetitions and imposes no star
condition on the two chosen indices.

`HasPositiveEllipticComparisons.positivePairedCancellation` uses the family
and models in `HasPositiveEllipticComparisons` for a supercuspidal comparison
place $a$ and two distinct auxiliary places different from $a$. It assumes
the indicated square integrability and transfers and the absence of a full
lift in the family. By `globalLift_iff_target_equiv`, matching a target
model is equivalent to lifting at that place. Thus the fibre matching away
from $b$ consists of single failures there, and likewise at $w$. The type
comparison at a detecting test supplies a member of each fibre. Isotypic
characters agree with the model characters, so the opposite references are
exactly the target characters. Apply `kpMixedCancellation` in both orders
and identify the two double sets. The positive fibre ratio on the first
detecting test now gives `HasKPPositivePairedTrace.of_scale`.

`lift_or_positivePairedCancellation` applies this argument to any complete
orthogonal family of irreducible subspaces, for a nonzero finite invariant
quotient measure. It assumes positive $r$, matched source powers, compatible
central characters, the specified field identifications, finite character
lifts, a supercuspidal source at $a$, auxiliary discrete series at $b,w$,
and switching transfer. As in `lift_or_pairedCancellation`, adjoin $a,b,w$
to the finite exceptional set of ordinary goodness and change the transfer
splittings to those of the local lifts. The result follows by applying
`positiveEllipticComparisons` and separating the case of a full member.
The alternative alone does not rule out cancellation or imply uniqueness.
