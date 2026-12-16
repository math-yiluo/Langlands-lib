# Hecke words and the finite set of modified units

This is a variant of the tensor argument in `KPTraceWordFactors` for the
trace comparison of Flicker and Kazhdan (1986), §§19–20. It allows a
finite set of changes to the cover level among the places used for
spherical Hecke operators.

`MatchingWithTail` specifies the following data for the original factors.

* Beyond a finite set $S$ the factors and characters satisfy `TameOutside`.
  Inside it the factors satisfy `LocalTest`.
* The linear character is trivial on the integral centre outside the
  selected finite places $S_0$.
* For $S_0$ together with the infinite places we have `LocalMatching` for
  the central averages, with the elliptic support witness in $S_0$. A place
  of $S_0$ also supplies the required vanishing at exceptional powers.

The two sets need no disjointness or containment assumption. An insertion
can affect a place of $S$ outside $S_0$.

`wordFactors_continuous` projects a word onto one place and applies the
compact support, continuity and anti-genuineness lemmas for insertion. On
the linear side unramifiedness implies continuity of the central character.
On the cover side continuity is supplied directly, allowing ramification.
Thus `kpTraceInsertWord.center` commutes both central averages through the
insertions, and `WordMatch` gives the desired orbital identity.

`MatchingWithTail.words` assumes `TensorAverages`, continuous cover
characters and insertion coordinates at the outside places, and local
`WordMatch` there. For a word supported at $R$ use $S\cup R$ for
`MatchingFactors`. Outside that union the original tail is unchanged.
At places of $R$ use the local insertion lemma for test properties. At
every finite place in the union outside $S_0$ use the same lemma for
matching, including with an empty local word. The infinite places and
$S_0$ retain their original factors, so both distinguished support
conditions persist.
