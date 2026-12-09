# The Jacquet module isolating a terminal segment member

`KPCuspidalSegment.terminalMemberSplitShape` cuts off the final member
of a cuspidal segment. It retains a first block for the prefix when
the segment has at least two members and uses a single block otherwise.

`KPCuspidalSegment.exists_genuineTensor_terminalMemberJacquet` assumes the
product calculus, existence of a socle for every cuspidal segment, and a
comparison with cochain identically one along the terminal split. Given a
segment socle, the theorem gives a genuine metaplectic tensor presentation
of its normalized Jacquet module along that split. The factors are
irreducible, and the factor at the last block index has the weak class of
the segment's final member.

For a segment of length at least two, the proof uses the split Jacquet
formula with the prefix and a one-member terminal segment. The terminal
socle has the weak class of that member by the one-block product
comparison. For a one-member source segment the Jacquet module has
the one-block tensor presentation of the source socle, with the same
weak class comparison.

The split formula comes from Kaplan, Lapid and Zou, *Classification
of irreducible representations of metaplectic covers of the general
linear group over a non-archimedean local field*, Proposition 7.2, p. 1082.
