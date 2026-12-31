# A common chamber for the two absolute sections

`WeylCup.Normalizers.Alignment.geometricPair` and `dualPair` construct a signed pair of words together with its absolute `Sections`. These are the inputs to `DiagramChamberDirection` for the geometric and dual normalizers in the comparison of absolute transfer factors in Waldspurger §5.4. The normalization comparison in `DiagramSectionChamber` refers to Mœglin–Waldspurger I.6.3 (13), p. 164. The projections use the indivisible restricted directions of the same diagram. Each pair retains the supplied absolute sections, so its chamber lifts and inversion sets refer to the original words.

Both constructions take an alignment of normalizers, `LatticeSection` data for both words, a system of directions, a cocharacter giving its positive half and strict positivity tests on the two simple systems. They require compatibility of the actions on cocharacters, membership of the simple ambient signs in the coordinate torus, and conjugation of the inner simple signs into the ambient signs. They also require the coordinate evaluations of the norm signs and of the semisimple point. On the dual side the latter may be inverted separately on each direction. The geometric pair uses the centralizer root and folding formulas, and the dual pair uses the endoscopic root formula and injectivity of the map on roots.

The sign calculations use two facts about integral spans. `AbsoluteWord.readSigns` proves that all the signs on a generated lattice admit coordinates by induction under addition and integer multiplication. Injectivity of the torus map makes these coordinates additive. `compareSigns` uses the same induction to extend conjugation from the simple labels to the lattice. The geometric computation applies these facts to the two coroot lattices and their map into the ambient cocharacters.

For the dual computation let \(l\) map endoscopic characters to quotient characters and let \(p\) project the ambient cocharacters. The perfect pairings determine `pullCharacter` and `pushCocharacter` by
\[
 \langle \operatorname{pullCharacter}(x),t\rangle
 = \langle l(x),p(t)\rangle
 = \langle x,\operatorname{pushCocharacter}(t)\rangle .
\]
The first equality identifies the sign on the original character lattice. The second transports the chamber and action tests to the endoscopic roots. In each pair `LatticeSection.positive_iff` extends positivity to all absolute roots and the chamber projections account for multiples of indivisible restrictions. The two resulting label identities give the signed multiplication laws by `Alignment.ofSections`.
