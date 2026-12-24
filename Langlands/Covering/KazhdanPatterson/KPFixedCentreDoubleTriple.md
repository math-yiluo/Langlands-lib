# Two single exceptions and a double exception in one decomposition

`HasAtMostOneCompetitor.triple_or_infinite` combines the alternatives of
`KPFixedCentreNonelliptic` and `KPFixedCentreDoubleEscape`. Take a complete
orthogonal family of irreducible subrepresentations. Fix a supercuspidal
source place `a` and two other distinct auxiliary discrete series places
`b,w`. Assume the source, measure and central data of the theorem, matched
source powers, finite character lifts, and at most one weak lift in the
family elliptic at each of the pairs `(a,b)` and `(a,w)` separately. If the
unique finite lift conclusion for `(a,b)` fails, one of two things happens.

* The family contains a `HasSingleRayException` at each of `b` and `w`,
  and a member with exact exception set `{b,w}` nonelliptic at both.
  These three members are distinct by their exception sets. At a single
  exception the member is nonelliptic there, yet on tests supported in the
  elliptic power locus its isotypic character is a nonzero complex multiple
  of a fixed-centre target character detected on this locus.
* `HasInfiniteDoubleTypes` holds. A sequence of weak lifts in the family
  matches outside a common finite set omitting `a`. All are nonelliptic at
  both `b,w`, and have an elliptic star value at a fixed one of these two
  places. At another fixed place they all miss the lift and their isotypic
  characters are pairwise distinct for a common choice of local data.

`full_in_family` places a full lift in any complete family up to unitary
equivalence. Indeed it lies in the discrete part, so orthogonality to the
whole family would force it to be zero. Nonorthogonality yields an
intertwining isometry between irreducibles. Transport the genuine and
central actions and each local isotypic witness. The competitor bound
then gives uniqueness for `(a,b)`, so failure for this pair also rules out
success for `(a,w)`.

Apply the single-place alternative in both orders. In its sequence case,
variation at the other place makes the members distinct. The second
competitor bound allows at most one term elliptic at the test place.
Discard a prefix through that term if necessary. In the sequence case of
the double-place alternative, choose a place of variation and one of `b,w`
with star values outside the set of variation. Nonellipticity precludes a
lift at either auxiliary place by `elliptic_of_auxiliary_lift`. Thus every
sequence case gives `HasInfiniteDoubleTypes`. The three finite cases give
the stated triple. This deduction assumes no switching property and does
not exclude either outcome.
