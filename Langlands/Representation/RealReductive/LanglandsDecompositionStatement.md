# The Langlands decomposition for groups of inner type

`LanglandsDecompositionStatement` takes a linear real reductive group `R` of
inner type and a parabolic pair `P`. It identifies the induction subgroup
`P.inductionSubgroup` with the full parabolic `P.parabolicSubgroup` and
the Levi `Z_G(A)` with the intersection of that parabolic and its image
under the Cartan involution. Part (iii) of `CentralizerRealReductiveStatement`
then identifies multiplication `M × A × N → P` as a homeomorphism. The
identification `Z_G(A) = MA` is supplied by the decomposition
`ParabolicPair.zeroLeviPart_mul_splitPartExp` in `ParabolicLanglands`.

The statement also asserts that `P.leviGroup` is of inner type and inherits
`IsConnectedRealPoints` from `R`. Connected real points means that the group
consists of all the real points of an algebraically connected hull. The Levi
hull is the centralizer of the split torus with Lie algebra `𝔞`.

Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de Lie
réductifs. II*, §1.2, printed p. 197 (1990), use the largest Cartan-stable
subgroup of a parabolic as the Levi in Harish-Chandra's class and give the
Langlands factors there. Knapp, *Representation Theory of Semisimple
Groups*, §V.5, (5.7) and (i)–(iii), printed p. 133 (1986), gives the factors
for the connected case. Borel, *Linear Algebraic Groups*, second edition,
Corollary 11.12, printed p. 152 (1991), gives the algebraic connectedness
of a torus centralizer.
