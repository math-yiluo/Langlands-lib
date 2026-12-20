# Simultaneous tests for adjacent Jacquet slices

This is a reduction for the comparison in stages of AGIKMS v3, §§2.1–2.3
(in particular the proof of Lemma 2.2.1, p. 39). It concerns the split
nonarchimedean general linear group. The reduction uses smoothness and
character averaging to separate two questions, the comparison on test
sections and its extension to all sections.

Fix adjacent blocks, a complex parameter and an outside dual tensor.
`SliceMatch` relates a section before the exchange and a section after it.
The latter must have a system of two-block sections as in `TargetSlices`,
with the outer half modulus removed and the tensor factors reindexed.
At each ambient group element the pair Jacquet evaluations of this system
and of the original pair slice must agree. No linear dependence of the
chosen system on the exchanged section is required.

`SliceMatch.compare` assumes that the ambient evaluations agree for
matching sections in two test subspaces, each stable under the upper
unipotent and detecting every functional for its entrywise character.
It proves the same identity on all matching sections. For addition and
scalar multiplication the proof combines the witnessing systems pointwise
and uses linearity of pair evaluation. Simultaneous translation by an
upper unipotent element translates the argument of the witnessing system
on the right, by associativity. Thus the relation satisfies all three
closure conditions of `TestsCharacter.compare`. The entrywise character
has open kernel by continuity on the nonarchimedean group (and is trivial
in degree zero). An increasing exhaustion by compact open subgroups
therefore permits the same character average on both sections. The
ambient forms used here are the Whittaker functionals pulled back by the
source equivalences. This argument leaves the choice of test subspaces
and the integral comparison there as hypotheses.
