# Normalized compactly supported Schwartz tests

`RealReductiveGroup.normalizeCoverTest` scales a continuous complex-valued test
by the reciprocal of its integral. For a finite central cover,
`RealReductiveGroup.exists_normalized_coverSchwartz_bump` gives a continuous
Schwartz test supported in any prescribed neighborhood of the identity. Both
its integral and the integral of its absolute value are one. The Borel measure
must be finite on compact sets and positive on nonempty open sets.
`exists_normalized_coverSchwartz_local_bump` gives the open defining set,
ambient smooth function, and compact support bound of the normalized test.

The proof chooses a local sheet through the identity of the cover. The
projection followed by the linear group embedding induces the topology on
this sheet. A compact neighborhood in the sheet therefore contains the
restriction to the sheet of some ambient identity neighborhood. The proof
chooses a smooth nonnegative ambient bump there and extends the restriction
by zero. `coverLocalTest_mem_schwartz` gives the Schwartz property. The bump
equals one at the identity, so its continuous absolute value has positive
integral by open positivity. The same scalar normalizes the test and its
ambient defining function, so the normalized restriction is still a local
cutoff.

Bernstein and Krötz use tests supported near the identity in the uniform
Dirac approximation of *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5, Lemma 12.6. The construction here provides such a
normalized local test on the cover.
