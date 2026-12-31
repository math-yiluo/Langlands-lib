# Compact factors under tame Hecke words

Fix a number field and KP trace cover data of degree $n$ and rank $r+1$.
Let $V$ be a finite set of finite places containing every non-tame place
among the finite places. A word lists triples consisting of a place outside
$V$, a standard Hecke index, and a Boolean specifying the choice of test
or adjoint. Places may occur repeatedly.

`KPTraceCoverData.tameWordFactors` inserts this word into the local factors
of a covering tensor. It uses the chosen local parameters, tame splittings,
and Haar measures of `tameWordKernel`. The lemma `away` leaves each factor
outside the word unchanged. The lemma `genuine` preserves the transformation
law for the inverse coefficient character. Under this law `tensor` identifies
the resulting restricted tensor with convolution of the original tensor
by `tameWordKernel`. These conclusions follow from `kpTraceInsertWordAt`
using the local embedding identity `traceLocalEquiv_embedding`.

For $r>0$ and uniformizing parameters, `tameWordFactors.finiteMatch` proves
finite orbital matching at **every** finite place after inserting the same
word on the ordinary and covering sides. It assumes matching at the places
of $V$ and the two standard tail units elsewhere. At places in $V$ the
result follows from the two `away` formulas. At each other place,
`kpTraceInsertWordAt.place` gives the ordered subword of letters there.
The local formulas in `KPTraceSphericalWords` identify the two families of
letters. The linear unit is the indicator of the integral subgroup.
For the cover, `KPSectionFinitePair.covered_unit_eq` in
[KPSectionTameFactors](KPSectionTameFactors.md) transports the tail unit
through the local twisted equivalence. On the integral subgroup the section
maps into the range of the tame lift. Dividing by this lift leaves just the central
coefficient, so evaluating the inverse character gives the covered integral
unit. Off that subgroup both tests vanish. The result now follows from
`tameCompactWordMatch` and `kpSphericalOrbitalTransfer`, also for the empty
subword. No comparison of infinite orbital integrals is asserted here.
