# Genericity from proper splittings and relevant double cosets

`CosetInductionStatement` gives a conditional form of Theorem D.1.2 and
Corollary D.1.3 of AGIKMS, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, pp. 180–181, for the connected packets
of a table over a nonarchimedean local field of characteristic zero.
The regular tests are those of `KostantInduction`, and the individual
functional bound at the source follows from the geometry below.

For a tempered connected packet with more than one member fix a
Whittaker datum \((U,\chi)\). Require `RelevantCosets` for this datum
and the packet Haar measure. Thus a measure preserving involutive
anti-automorphism \(\tau\) preserves \(U,\chi\), and whenever
\(axb=x\) forces \(\chi(a)\chi(b)=1\) for \(a,b\in U\), there are
\(a,b\in U\) with \(a\tau(x)b=x\) and \(\chi(a)\chi(b)=1\).
Assume `KostantSplits` with `LowerAt`. For every connected sign nonzero
modulo the central relations, this includes the ordered factors in the
family, the product character identity and the signed comparison inputs
on the three realized charts. Each factor, when tempered and of strictly
smaller standard dimension, must have the individual functional bound
and satisfy `GenericAt` at every datum. Then `GenericAt` holds for the
chosen source datum.

For the family assertion use the same nonsingleton hypotheses for every
tempered key and datum, omitting the lower clauses. At every tempered
singleton and every datum assume the group is trivial or assume `ECR1`
and `PrincipalCalibration` for the given principal transfers. Then each
tempered packet has total Whittaker multiplicity one for every datum and
the unique generic member has identically trivial pairing for that datum.

The proof uses strict descent in standard dimension separately on each
side. It still requires the geometric calculations for the actual groups,
including the double coset condition, and the character identities on
the specified tests. No local intertwining relation enters the assumptions.
