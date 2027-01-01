# Cancelling the intermediate Levi terms

`intermediateGermCancellation` compares the two finite sums before
applying any ambient test. For each `GermPairTerm`, `cancel_term` uses
two clauses of the supplied local induction hypotheses.

* The upper Levi has strictly larger image. Its selected comparison data
  therefore give `MeasuredAgreement` on geometric distributions. Given
  such a distribution and any quotient test, `measured_apply` lifts both
  through the surjective Haar line coordinate maps. Substituting these
  lifts in the measured equality and using extensionality gives equality
  of the two upper distributions.
* The lower pair belongs to a prior triplet. The containment of the
  centres and the selected pair of germs give `EndoscopicGermIdentity`
  for that triplet. The support inclusion `GermPairTerm.restrict` makes
  the original equisingular filter finer than the lower one. Thus near
  the source centre the two lower values agree and the common value
  lies in `sourceOver` at the intermediate centre. In particular it is
  geometric, so the upper comparison applies to it.

Finiteness gives a common neighbourhood on which every pair of composites
agrees. Summing proves equality of the two middle distributions there.
For a fixed ambient quotient test $f$, intersect this neighbourhood with
those of the two identities in `PairedGermExpansion`. Subtract the
invariant identity from the endoscopic one and cancel the middle sums.
Writing $E$ for `weightedDefect` and $u$ for `D.ordinary`, one obtains

$$
E(\gamma)(f)=(g^{\mathcal E}-g)(\gamma)(f)+E(u\gamma)(f).
$$

The neighbourhood for this identity can depend on $f$. The convergence
in `regularEquisingular` pulls it back to the ambient regular rows. The
ambient difference remains in both identities.
