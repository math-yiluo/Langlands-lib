# The highest derivative of a product of segment socles over local fields

`Langlands.AllFieldBZ.Classification.segmentSocleProductHighestDerivative F T`
proves `SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T` for every
nonarchimedean local field package `F` and topological data `T`. Fix a
continuous, nontrivial unitary additive character \(\psi\) of \(F\) (the
Lean type `Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter`, whose
fields require continuity and nontriviality), a rank \(n\), which may be
zero, and a datum `d : SegmentProductDatum T n`: an ordered family
\(\Delta_1,\dots,\Delta_q\) of segments (\(q\ge 0\)) with one block
\(A_i\) of degree \(\deg\Delta_i\) for each, the degrees adding up to
\(n\). Its representation `d.induced` is the normalized product
\(A_1\times\dots\times A_q\) along the block shape of the degrees. Assume
`d.HasSegmentSocles`: every \(A_i\) is an actual socle of \(\Delta_i\)
(`IsSegmentSocle`). Nothing is assumed about the order of the segments or
their linkage, and segments may repeat.

Write \(r_i\) for the cuspidal rank of \(\Delta_i\), \(D^j\) for
`generalLinearDerivative T ψ n j hj`, and let \(k\le n\) with
\(k=\sum_i r_i\). The theorem proves:

1. for every \(j\le n\) with \(k<j\), the carrier of \(D^j(\texttt{d.induced})\)
   is a `Subsingleton`;
2. there is a datum `d'` of degree \(n-k\) with segment socles whose list of
   segments is the list of segments of `d` with each \(\Delta_i\) of length
   at least two replaced by \(\Delta_i^-\) (same base, length one less) and
   each \(\Delta_i\) of length one removed, in the original order, and an
   isomorphism of smooth representations
   \(D^k(\texttt{d.induced})\cong \texttt{d'.induced}\);
3. if every \(\Delta_i\) has length one, then \(D^k(\texttt{d.induced})\)
   has complex dimension one.

The statement does not assert that \(D^k(\texttt{d.induced})\) is nonzero.
When \(q=0\), clause 2 holds with `d'` the empty datum.

## Dependencies

- `segmentSocleDerivative F T`, which proves
  `SegmentSocleDerivativeStatement.{uF,uV}`: for an actual socle \(A\) of a
  segment \(\Delta\) of length \(m\), rank \(r\) and degree \(mr\), the
  derivative \(D^jA\) vanishes for \(0<j\le mr\), \(j\ne r\); for \(m=1\)
  the derivative \(D^rA\) has dimension one; for \(m\ge 2\) the derivative
  \(D^rA\), transported along \(mr-r=(m-1)r\) by `generalLinearRankCast`,
  is an actual socle of \(\Delta^-\).
- From the module
  `Langlands.AllFieldBZ.Representation.Derivative.HighestProduct`:
  `HighestProduct.subsingleton_above` and
  `HighestProduct.highestProductIso`. For smooth representations \(A\) of
  \(\mathrm{GL}_a(F)\) and \(B\) of \(\mathrm{GL}_b(F)\) whose derivatives
  vanish above \(r\) and above \(s\) respectively, the derivatives of
  \(A\times B\) vanish above \(r+s\), and, for \(r\le a\), \(s\le b\),
  \(D^{r+s}(A\times B)\cong D^rA\times D^sB\), transported along
  \((a-r)+(b-s)=(a+b)-(r+s)\).
- From the module
  `Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly`,
  in the namespace `SegmentProductOrderedAssembly`: `cons` (prepend a
  segment and its block to a datum), `cons_segments`,
  `cons_hasSegmentSocles`, `datum_cons` (a datum with \(q+1\) entries is
  the `cons` of its first entry with the datum of the others),
  `nonempty_cons_iso_binary`
  (\((\texttt{cons}\ \Delta\ A\ d).\mathrm{induced}\cong A\times d.\mathrm{induced}\)),
  `nonempty_iso_omit_left_line` (a factor of rank zero and dimension one
  can be omitted on the left), `rankCast`, `rankCast_hasSegmentSocles`,
  `rankCast_induced` (a datum regarded in an equal ambient rank) and
  `finrank_zeroDatum` (a datum of degree zero induces a line).

## The implemented argument

**Elementary bounds.** The private lemma `rank_le_degree` gives
\(r\le\deg\Delta\) for every segment, since its length is positive, and
`rank_sum_le` gives \(\sum_i r_i\le n\) for every datum of degree \(n\).

**Rank transports.** The private definition `binaryRankIso` identifies,
for \(a=a'\), \(b=b'\), \(a+b=c=a'+b'\), the transport to rank \(c\) of
\(A\times B\) with the transport to rank \(c\) of the product of the
transports of \(A\) to rank \(a'\) and of \(B\) to rank \(b'\); after
substituting the equalities it is the identity. The private lemma
`omitLine` is `nonempty_iso_omit_left_line` after substituting \(a=0\):
if \(a=0\), \(a+b=c\) and \(\dim A=1\), then the transport of
\(A\times B\) to rank \(c\) is isomorphic to the transport of \(B\) along
\(b=c\).

**The inductive claim.** The private definition `truncateSegment` sends
\(\Delta\) to `some` \(\Delta^-\) if its length is at least two and to
`none` otherwise; the list in clause 2 is the `filterMap` of the list of
segments by this function. The private proposition
`ProductCalculation T ψ d k hk` is the conjunction of clauses 1 and 2 for
the datum `d` at the order \(k\).

**Prepending one segment.** The private lemma `cons_calculation` takes a
segment \(\Delta\) of rank \(r\), an actual socle \(A\) of \(\Delta\), a
datum `d` of degree \(n\) and \(s\le n\) with
`ProductCalculation T ψ d s`, and proves
`ProductCalculation T ψ (cons Δ A d) (r + s)`. The first clause of
`segmentSocleDerivative` makes \(D^jA\) vanish for \(r<j\le\deg\Delta\),
and the hypothesis makes \(D^j(\texttt{d.induced})\) vanish for
\(s<j\le n\). Let \(e_P\) be the isomorphism of
`nonempty_cons_iso_binary` of
\((\texttt{cons}\ \Delta\ A\ d).\mathrm{induced}\) with
\(A\times\texttt{d.induced}\).

- *Vanishing.* For \(r+s<j\), `subsingleton_above` makes
  \(D^j(A\times\texttt{d.induced})\) vanish, and \(D^j\) applied to
  \(e_P\) is an isomorphism, whose underlying linear equivalence carries
  the vanishing back.
- *The isomorphism.* Let \(e_B\) be the isomorphism of
  \(D^s(\texttt{d.induced})\) with \(\texttt{d'.induced}\) from the
  hypothesis, \(a=\deg\Delta-r\), \(b=n-s\) and
  \(c=(\deg\Delta+n)-(r+s)\). Then \(D^{r+s}\) of \(e_P\), followed by
  `highestProductIso` and the product of the identity of \(D^rA\) with
  \(e_B\), gives
  \(D^{r+s}((\texttt{cons}\ \Delta\ A\ d).\mathrm{induced})\cong
  D^rA\times\texttt{d'.induced}\), transported along \(a+b=c\).
  - If \(\Delta\) has length \(m\ge 2\): then \(a=(m-1)r=\deg\Delta^-\)
    (`Nat.sub_mul`), and the third clause of `segmentSocleDerivative` says
    that the transport \(A'\) of \(D^rA\) to rank \(\deg\Delta^-\) is an
    actual socle of \(\Delta^-\). The new datum is
    `cons Δ⁻ A' d'`, regarded in rank \(c\) by `rankCast`; it has segment
    socles by `cons_hasSegmentSocles` and `rankCast_hasSegmentSocles`, and
    its segment list is \(\Delta^-\) followed by the segments of `d'`,
    which is the truncation of \(\Delta\) followed by the segments of
    `d`, by `cons_segments` and the hypothesis on `d'`. The isomorphism
    composes the one above with `binaryRankIso`, with the transport of
    the inverse of `nonempty_cons_iso_binary` for `cons Δ⁻ A' d'`, and
    with `rankCast_induced`.
  - If \(\Delta\) has length one: then \(a=0\), and the second clause of
    `segmentSocleDerivative` gives \(\dim D^rA=1\). The new datum is `d'`
    regarded in rank \(c=b\); its segment list is that of `d'`, because
    \(\Delta\) is removed by the truncation. The isomorphism composes the
    one above with `omitLine` and `rankCast_induced`.

**Induction on the number of entries.** The private lemma
`product_calculation` proves, by induction on \(q\), that every datum
with segment socles and \(q\) entries satisfies
`ProductCalculation T ψ d k hk` at \(k=\sum_i r_i\).

- For \(q=0\), the degree and \(k\) are \(0\), so no order \(j\) with
  \(0<j\le 0\) exists, and `d'` is the same empty datum, regarded in rank
  \(0-0\), with the identity isomorphism.
- For \(q+1\) entries, `d` splits into its first segment and block and the
  datum of the remaining \(q\) entries, of degree
  \(\sum_{i}\deg\Delta_{i+1}\). The induction hypothesis applies to the
  remaining entries at \(s=\sum_i r_{i+1}\), which is at most their degree
  by `rank_sum_le`. Since \(k=r_0+s\) (`Fin.sum_univ_succ`),
  `cons_calculation` applies, and `datum_cons` identifies the `cons` of
  the first entry with the remaining datum with `d`.

**The theorem.** Clauses 1 and 2 are `product_calculation` at
\(q=\) `d.length`. For clause 3, if every segment has length one then
\(\deg\Delta_i=r_i\) for all \(i\), so \(n=\sum_i\deg\Delta_i=k\). The
datum `d'` then has degree \(n-k=0\), and the private lemma
`finrank_datum_zero` (`finrank_zeroDatum` after substituting \(n-k=0\))
says that `d'.induced` is a line. The linear equivalence underlying the
isomorphism of clause 2 (`SmoothRep.equivOfIso`) gives
\(\dim D^k(\texttt{d.induced})=1\).

## Source

The result is the first statement of the Lemma of Zelevinsky (1980),
§6.6, printed p. 189: the highest derivative of
\(\pi(a)=\langle\Delta_1\rangle\times\dots\times\langle\Delta_r\rangle\)
equals \(\pi(a^-)\), where \(a^-=\{\Delta_1^-,\dots,\Delta_r^-\}\) and
empty parts \(\Delta_i^-\) are dropped. Zelevinsky derives it from
Theorem 3.5 (printed p. 182), §4.1 and Bernstein–Zelevinsky (1977),
4.6; the same argument appears in §4.3, printed p. 184: "By 3.5 and [I],
4.6 the highest derivative of \(\pi\) equals
\(\langle\Delta_1^-\rangle\times\dots\times\langle\Delta_r^-\rangle\)". The
product over the empty family is the identity representation of
\(G_0=\{e\}\) (§6.5, printed p. 189). The product rule is the Leibniz
filtration of Bernstein–Zelevinsky (1977), Lemma 4.5, printed p. 455, with
Corollary 4.6 on the same page. The Lean statement holds for every
ordering of the segments, not only for the orderings of §6.1(a), and it
gives an isomorphism of representations, at the order \(\sum_i r_i\),
rather than an equality in the Grothendieck group. Clause 3 is the case
in which every \(\Delta_i^-\) is empty, so that \(\pi(a^-)\) is the
identity representation of \(G_0\).

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`
