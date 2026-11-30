# The rank-one conjugation and centrality argument

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.steinbergRankOneCentrality`
proves `Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityStatement.{u, v}`
at arbitrary universe levels `u` and `v`, with no further hypothesis. The
statement is in the module
`Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityStatement`. For
every field \(F\) and rank-one presentation data `D : SteinbergPresentationData ι`
whose root indices are exactly one index \(\alpha\) and its opposite
\(-\alpha\ne\alpha\), the kernel of the projection
`SteinbergGroup.toTorusDefectQuotient D`, from the group presented by root
additivity (A) and the rank-one relation (B′) onto the quotient that also
imposes torus multiplicativity (C), lies in the center of `SteinbergGroup F D`.
The proof uses (A) and (B′) only. It makes no assumption on the
characteristic or the cardinality of \(F\), so it covers the fields with two
and three elements.

## Notation

In `SteinbergGroup F D` write \(x_\beta(t)\) for `rootGenerator D β t`, and
\(-\beta\) for `D.opposite β`. The Weyl word is
\(w_\beta(a)=x_\beta(a)x_{-\beta}(-a^{-1})x_\beta(a)\) and the torus word is
\(h_\beta(a)=w_\beta(a)w_\beta(-1)\), for \(a\in F^\times\). These are
`SteinbergGroup.weylWord` and `SteinbergGroup.torusWord`. The torus defect is
\(d_\beta(a,b)=h_\beta(a)h_\beta(b)h_\beta(ab)^{-1}\), `SteinbergGroup.torusDefect`.
In rank one, relation (B′) says
\(w_\beta(a)x_\beta(u)w_\beta(-a)=x_{-\beta}(-a^{-2}u)\) for every index
\(\beta\), every \(a\in F^\times\) and every \(u\in F\).

## The conjugation formulas

The module proves these formulas, which hold for every rank-one presentation
and every index \(\alpha\).

- `SteinbergPresentationData.weylWord_neg_of_additive`: in any group, a family
  of elements satisfying root additivity has \(x_\beta(0)=1\) and
  \(x_\beta(-t)=x_\beta(t)^{-1}\). Hence its Weyl words satisfy
  \(w_\alpha(-a)=w_\alpha(a)^{-1}\). The specialization to the Steinberg group
  is `SteinbergGroup.weylWord_neg`.
- `SteinbergGroup.conj_weylWord_rootGenerator`: by (B′) and
  \(w_\alpha(-a)=w_\alpha(a)^{-1}\), conjugation by \(w_\alpha(a)\) sends
  \(x_\alpha(t)\) to \(x_{-\alpha}(-a^{-2}t)\).
- `SteinbergGroup.conj_weylWord_opposite_rootGenerator`: conjugation by
  \(w_\alpha(a)\) sends \(x_{-\alpha}(t)\) to \(x_\alpha(-a^2t)\). The proof
  applies the previous formula with \(-a\) in place of \(a\) and \(-a^2t\) in
  place of \(t\), which gives
  \(w_\alpha(-a)\,x_\alpha(-a^2t)\,w_\alpha(-a)^{-1}=x_{-\alpha}(t)\), and then
  conjugates by \(w_\alpha(a)=w_\alpha(-a)^{-1}\).
- `SteinbergGroup.conj_torusWord_rootGenerator` and
  `SteinbergGroup.conj_torusWord_opposite_rootGenerator`: composing the two
  formulas for \(w_\alpha(a)\) and \(w_\alpha(-1)\), conjugation by
  \(h_\alpha(a)\) sends \(x_\alpha(t)\) to \(x_\alpha(a^2t)\) and
  \(x_{-\alpha}(t)\) to \(x_{-\alpha}(a^{-2}t)\).

## Proof of the theorem

Let \(\gamma\) be the index given by the second hypothesis, so that every index
is \(\gamma\) or \(-\gamma\). Since `D.opposite` is an involution, for any two
indices \(\alpha,\beta\) one has \(\beta=\alpha\) or \(\beta=-\alpha\).

By `SteinbergGroup.ker_toTorusDefectQuotient` the kernel is the normal closure
of the set of torus defects \(d_\alpha(a,b)\). The center is a normal subgroup,
so by `Subgroup.normalClosure_le_normal` it suffices to show that each
\(d_\alpha(a,b)\) is central.

Fix \(\alpha\), \(a\) and \(b\). The inner automorphisms of
\(h_\alpha(a)h_\alpha(b)\) and of \(h_\alpha(ab)\) agree on every generator
\(x_\beta(t)\). If \(\beta=\alpha\), both send \(x_\alpha(t)\) to
\(x_\alpha(a^2b^2t)\). If \(\beta=-\alpha\), both send \(x_{-\alpha}(t)\) to
\(x_{-\alpha}((ab)^{-2}t)\). Two homomorphisms out of `SteinbergGroup F D` that
agree on the root generators are equal (`SteinbergGroup.hom_ext`), so the two
inner automorphisms are equal. Hence the inner automorphism of
\(d_\alpha(a,b)\) is the identity, that is, \(d_\alpha(a,b)g\,d_\alpha(a,b)^{-1}=g\)
for every \(g\), and \(d_\alpha(a,b)\) lies in the center
(`Subgroup.mem_center_iff`).

The hypothesis \(-\alpha\ne\alpha\) of the statement is not used by the proof.

## Sources

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups`. In the chapters cited here the PDF
page is the printed page plus 13.

- Chapter 6, Lemma 37(a) and (d), printed p. 44: in rank one, (A) and (B′)
  imply \(w'_\alpha(t)x'_\beta(u)w'_\alpha(-t)=x'_\gamma(ct^{-\langle\beta,\alpha\rangle}u)\)
  with \(\gamma=w_\alpha\beta\), and
  \(h'_\alpha(t)x'_\beta(u)h'_\alpha(t)^{-1}=x'_\beta(t^{\langle\beta,\alpha\rangle}u)\).
  Its proof obtains the case \(\beta=-\alpha\) of (a) from the case
  \(\beta=\alpha\) through \(w'_\alpha(t)^{-1}=w'_\alpha(-t)\). The formulas
  above are these two parts with \(\langle\pm\alpha,\alpha\rangle=\pm2\) and the
  sign \(c\) made explicit.
- Chapter 6, relations (A), (B′), (C) and Theorem 8, printed p. 43, and the
  proof of Theorem 8(b), printed p. 45: the group \(G'\) presented by (A) and
  (B′) in rank one, with
  \(w_\alpha(t)x_\alpha(u)w_\alpha(-t)=x_{-\alpha}(-t^{-2}u)\) and
  \(h_\alpha(t)=w_\alpha(t)w_\alpha(-1)\), and the group \(G''\) obtained by
  adding (C), which maps isomorphically onto the universal Chevalley group.
- Chapter 7, the definition of a central extension and Example (a), printed
  p. 47: the projection \(\pi:G'\to G\) of Chapter 6 is a central extension,
  that is, \(\ker\pi\subseteq Z(G')\). Since \(G''\to G\) is an isomorphism,
  \(\ker\pi\) is the kernel of \(G'\to G''\), which is the kernel considered
  here. The proof here does not use \(G\); it is the direct argument from
  Lemma 37(d) described above.
