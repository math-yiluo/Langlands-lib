# Identity twist and ordinary weighted traces

`IdentityComparisonStatement` compares the regular twisted prescription of
Waldspurger, *La formule des traces locale tordue*, §§2.7 and 5.4, with
Arthur's ordinary µ prescription in *Canonical normalization of weighted
characters and a transfer conjecture*, §2, (2.4), p. 5. It uses the
compact smooth test space for the real weighted characters in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, pp. 468–470.

Take the normalized induction \(\pi\) from a unitary admissible zero Levi
representation of finite length with a complex split exponent. Use \(G\)
as its own twisted space with both multiplication actions, trivial
character, and base point \(1\). The assertion `HasIdentityComparison`
gives the twisted action \(\tau(g)=\pi(g)\). For a left Haar measure
\(d\mu\), put
\[
 U_c(f)y=\int_G f(g)\pi(g)y\,c\,d\mu(g) \quad (c\ge 0).
\]
Here the test space is `ManifoldTestFunction` with `testTopology`.
Use the isotypic projections of the maximal compact on finite vectors,
with the continuous extensions \(\ell_i\) supplied by the assertion.

Fix a root set and Levi subspace as in `GMFamily`. Use the same chambers,
imaginary coordinates and Gram volume factors in the two formulas. On
each compact type take unitary maps and scalar factors as in
`PairedNormalizationStatement`, with common rank-one factors and base
point. The regularity, analyticity and rank-one transition hypotheses are
those of that statement. Write \(M_i\) for the weight restored from the
paired maps, \(C_i\) for the ordinary `regularBlock` with identity outer
maps, and \(W_i\) for `limitOp` of \(C_i\). Assume `HasRayValues` for the
\(C_i\) on every smooth vector. These are assumptions on the data at the
chosen representation. The assertion does not match them to specific
intertwining integrals or spectral exponents.

There are continuous linear maps \(A,L\) with
\[
 \ell_i A(f)y=M_i\ell_i U_1(f)\tau(1)y,\qquad
 L(f)=\operatorname{tr} A(f).
\]
The operator is trace class and has finite rank on left compact-finite
tests. For every \(c\ge 0\) the ordinary formula satisfies
\[
 \sum_i\operatorname{tr}\big(W_i\ell_i U_c(f)|_{H_i}\big)=c L(f)
\]
with summation over compact types \(H_i\) in the sense of `HasSum`.
Every continuous linear form satisfying this sum formula on left
compact-finite tests equals \(cL\). In particular the ordinary formula at
\(c=1\) recovers the twisted trace at the identity twist. Positive \(c\)
rescales the Haar measure, and \(c=0\) gives the zero integral.
