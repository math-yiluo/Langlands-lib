# Ordered finite words in joint tests

For rank two and cocycle parameter zero, `kpJointWordLinear` and
`kpJointWordCover` apply a list of letters indexed by finite places outside
$V$ to the two families of finite factors. The ordinary letters use the
standard spherical tests. On the covering side one supplies the compact
open subgroups, Hecke elements in their corners, and maps into the local
coordinates of the cover. A Boolean flag selects the adjoint on either side.
The definitions use `kpTraceInsertWordAt`, with the rightmost letter acting
first.

The two `place` lemmas identify evaluation at an outside place with insertion
of `kpTracePlaceWord`, retaining order and repetitions. `kpJointWord_away`
leaves both factors unchanged at any place absent from the list. Thus
`kpJointFiniteData.word` requires the initial finite data and `WordMatch`
for the original factors at each outside place. It applies that hypothesis
to the extracted subword, uses `kpTraceInsertWord.covariant` for the
coefficient law, and removes the finite set of listed places to recover
the original tail conditions.

`kpJointFiniteSchwartz.word` preserves local constancy and compact support
under the additional continuity hypothesis on the covering maps. This
uses `kpTraceInsertWord.schwartz`, continuity of the ordinary completion
coordinate, and the Schwartz–Bruhat properties of the letter tests. It does
not require orbital matching.
