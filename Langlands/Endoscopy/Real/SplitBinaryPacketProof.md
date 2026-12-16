# The corrected outer sum for a split real binary packet

`Langlands.Endoscopy.Real.splitBinaryPacket` proves
[`SplitBinaryPacketStatement`](SplitBinaryPacketStatement.md) by supplying
four theorems to `SplitBinaryPacketStatement.of_line`. The refinement group
can be any finite group in universe `d` with the indicated surjection.

## From the Weil section to the real character

Let $G=\mathrm{SO}(\langle 2,-2d_0\rangle)(\mathbb R)$. Given $r^2=d_0$,
`binaryChart_exists` supplies a split chart. Fix any such chart
$e:\mathbb R^\times\simeq G$ and any stable Weil section with trivial
discriminant. `BinaryChart.exists_character` uses the first conclusion of
[`splitBinaryCentralizer`](SplitBinaryCentralizerProof.md) to write the split
matrix at $w$ as $\operatorname{diag}(\chi(w),\chi(w)^{-1})$, where
$\chi(w)^2=1$. Thus the two lines carry the same character.

The quadratic corollary of
[`RealWeil.abelianization`](../../Weil/RealAbelianizationProof.md) gives a
continuous character $\nu$ of the real units with

$$
 \chi(w)=\nu(N(w)),\qquad N(zj^b)=(-1)^b|z|^2,\qquad \nu(t)^2=1.
$$

Indeed the signed norm has commutator kernel, and every positive real unit
is a square, so the descended character is constant on each sign component.
The inverse chart is continuous, hence $\xi=\nu\circ e^{-1}$ is continuous.
The first matrix entry determines $\xi$ uniquely since $N$ and $e$ are
surjective (`BinaryChart.matches_unique`). Reflection acts by inversion,
so $\xi^2=1$ also gives the invariance needed for the line construction.

## One occurrence and both weighted sums

`binaryComparison_of_line` uses the other two theorems. Write
$q:C\simeq\Delta$ for `binaryComponent`, the determinant identification of
the full component quotient of the repeated lines with the group of order
two. Fix a surjection $p:D\twoheadrightarrow C$, a lift $s$ with
$q(p(s))=\theta$ the nonidentity element, and a character $\epsilon$ of
$\Delta$. The component acting on the line is $a=q(p(s))^{-1}=\theta$.

[`rankOneFibre`](RankOneFibreProof.md) gives the containment and twist
correspondence for `lineFibre`. For a label $l$ extending the trivial
character of $\ker q$, the refined character is $l\circ p$. Its dual trace
at $s^{-1}$ is $l(p(s))$. The extension acts at $(1,a)$ by
$l(q^{-1}(a))=l(p(s))^{-1}$. These factors cancel, leaving the correction
$\epsilon(a)$ on the Hilbert line. For any subgroup $H\le G$ with its Borel
measurable space and any measure $\mu$ for which $h\mapsto f(h)\xi(h)$ is
integrable, the weighted trace is therefore

$$
 v=\epsilon(\theta)\int_H f(h)\xi(h)\,d\mu(h).
$$

`binaryPacket` has a single occurrence with trivial pairing. The identity
isometry witnesses its stability, and the trivial $l$ witnesses the refined
trace at $v$. Summing over `Unit` gives `HasRefinedCosetSum` at $v$.

The one-dimensional block has odd dimension, as required by
[`evenOuterPacket`](EvenOuterPacketProof.md). The pairing remains trivial
under the identification with $\ker q$, the character line is irreducible
and unitary, and `characterLine_trace` gives its ordinary trace. Thus
`evenOuterPacket` gives uniqueness of the refined sum and its equivalence
at every $z$ to `HasEvenExtensionSum`. Each predicate holds exactly when
$z=v$. The latter includes existence of extensions on the original space
and the same weighted value for every choice of extension.

## Source conventions

This computes the packet side of (ECR), items (5)–(6), in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Containment, the twist at a fixed label and the inverse in the dual trace
follow Kaletha–Mezo, (5.2.5) on p. 33, the discussion after Lemma 5.2.5
on p. 36 and (6.1.1) on p. 38 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The comparison leaves $\epsilon$ arbitrary. Identifying the Whittaker
correction and proving transfer are separate questions.
