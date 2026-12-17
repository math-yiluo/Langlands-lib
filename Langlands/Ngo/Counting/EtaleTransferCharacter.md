# Descent of the character spaces

`Langlands.Ngo.Counting.EtaleTransfer.characters` derives the character-space
conclusion of `EtaleTransferStatement` from surjectivity on geometric group
points and the first cohomological assertion of that statement. This is the
linear algebra step in the finite étale comparison for Ngô, Proposition 8.1.13,
explained in [EtaleTransfer](EtaleTransfer.md). The deduction uses properness
of the map of schemes to form pullback. Its hypotheses supply the properties
of pullback that the torsor argument must establish.

Fix a degree and write \(t:V\to W\) for geometric pullback, \(h:G\to H\)
for the surjection on geometric group points, and \(A_p\) and \(B_q\) for
translation pullbacks upstairs and downstairs. For a character \(\chi\) of
\(H\), the two character spaces are intersections of eigenspaces. The lemma
`inverseOnCharacterSpace` proves
\[
  \bigl(\forall p,\ A_p(tv)=\chi(hp)\,tv\bigr)
  \quad\Longleftrightarrow\quad
  \bigl(\forall q,\ B_qv=\chi(q)\,v\bigr).
\]
Indeed, lift each \(q\) to a \(p\), use \(t B_{hp}=A_p t\), and cancel
\(t\) by injectivity. The converse follows by applying \(t\) to the equation
for \(hp\). Every vector in the upstairs character space is fixed by
\(\ker h\), since the inflated character takes the value one there. The
invariant-image hypothesis therefore supplies a preimage, which the
equivalence above places in the downstairs character space.

The restriction of \(t\) is thus bijective. In each degree the proof takes
its inverse \(e_i\), so \(t e_i(w)=w\). For any two given restrictions of
Frobenius, the images of \(e_i(F'_i w)\) and \(F_i(e_i w)\) under pullback
both equal the upstairs Frobenius applied to \(w\). Injectivity proves the
intertwining identity. The argument does not require every character space
to be Frobenius stable.
