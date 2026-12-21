# Agreement of packet labels across presentations

This is an algebraic criterion for the character formula of AGIKMS §1.10, pp. 29–31. It separates the choice of the target pairing from the comparison with endoscopy on supported tests.

Fix a target key and a distinguished presentation $q$, proper if any presentation is proper. `InducedLabels.Presentations` supplies counts, multiplicity freeness, splittings and the operator laws for each presentation. At the identity parabolic the correspondence must be transport of the residual occurrences along equality of keys. For a proper presentation $p$, `Compare` requires, for every marked occurrence and every component generator, lifts in both normalizers and a group intertwiner between the two inductions. It must commute with the two lifted operators on all sections and be nonzero on the marked summand. The lifts and intertwiner may depend on both indices.

`PacketReturnStatement` gives a unique labeling for $q$ which is also a labeling for each proper presentation. For an identity presentation $q$ it equals the packet pairing. If the packet pairing agrees with the resulting labeling, all presentations realize their counts with the specified scalar action. In particular the operators are compatible and the packet distribution at the word component plus the Arthur element equals the normalized operator sum on **every** test.

Under that same agreement, `Supported` for every presentation and word gives `ALIR`. Here `Supported` asks for equality of the endoscopic value and the operator sum on each matching pair with the required support. Both the choice of pairing in the proper case and these matched comparisons remain separate hypotheses of the implications.
