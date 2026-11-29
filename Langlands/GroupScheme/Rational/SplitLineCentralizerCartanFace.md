# The proper Cartan face of a split-line centralizer

Let \(G\) be a simply connected group over a field with a supplied split
pinning. Let \(C\) represent the centralizer of a closed copy of
\(\mathbb G_m\) in \(G\), and let \(D\) represent the derived subgroup of
\(C\). With the affine and locally finite-type hypotheses on \(G\) and
\(D\), `splitLineCentralizerCartanFace` gives a connected reductive
structure and a split maximal torus for \(C\). It also gives simple
connectedness of \(D\) and a split pinning whose simple vertices inject
into those of \(G\), preserve every Cartan entry, and omit at least one
vertex.

The proof conjugates the line to a cocharacter of the pinned torus whose
parabolic contains that of the positive regular cocharacter. The
relative-root sign criterion gives nonnegative pairings with the pinned
simple roots. Conjugating the centralizer inclusion gives a representative
of the dynamic centralizer, and the pinned torus factors through it as
a split maximal torus. `SplitPinning.standardLeviDerivedPinning` realizes
the simple roots with zero pairing as the based root datum of \(D\).
If all simple pairings vanish, all root pairings vanish, so the
cocharacter is zero by semisimplicity. A closed line has a nonzero
cocharacter, since otherwise monicity would identify the identity and
zero endomorphisms of \(\mathbb G_m\).

This derives the proper split Levi description that underlies the
lower-rank argument in Platonov and Rapinchuk, *Algebraic Groups and
Number Theory* (1994), §6.8, Proposition 6.22, printed p. 378 (PDF p. 388).
[Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
