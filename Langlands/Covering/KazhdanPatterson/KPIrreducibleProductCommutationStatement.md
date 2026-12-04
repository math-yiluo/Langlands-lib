# Irreducible products of genuine representations commute

This file states one proposition and does not prove it.
`KPIrreducibleProductCommutationStatement` says that an irreducible
Bernstein–Zelevinsky product of irreducible genuine representations of the
Kazhdan–Patterson covers does not depend on the order of its factors when
the order is reversed:
\[
(\pi_1\times\cdots\times\pi_k)_\omega\ \text{irreducible}
\;\Longrightarrow\;
(\pi_1\times\cdots\times\pi_k)_\omega\;\cong\;(\pi_k\times\cdots\times\pi_1)_\omega .
\]

## The statement

The parameter-\(c\) cover family is the one used in
`KPTwoSegmentProductStatement`. For each \(s\), \(G_s\) is the degree-\(n\)
cover of \(\mathrm{GL}_s(F)\) defined by the Steinberg pushout of parameter
zero twisted by the determinant twist with parameter \(c\), and the Hilbert
pairing is either the norm residue pairing or its inverse. The data are a
nonempty block shape \(B\) of \(r\) with \(k\) blocks, irreducible genuine
representations \(\pi_1,\dots,\pi_k\) of the covers of its blocks, and a
character \(\omega\) of the centre of the cover of \(\mathrm{GL}_r(F)\).
Let \(\tau\) be a metaplectic tensor product of \((\pi_1,\dots,\pi_k)\) on
the covered Levi of \(B\), in the sense of
`IsGenuineMetaplecticTensorProduct`, for a comparison \(m\) and the
character \(\omega\). Let \(\tau'\) be one of the reversed family
\((\pi_k,\dots,\pi_1)\) on the covered Levi of `B.reverse`, for a comparison
\(m'\) and the same \(\omega\). The products are the normalized inductions
`kpNormalizedInduction` along the standard parabolics:
\((\pi_1\times\cdots\times\pi_k)_\omega\) is the induction of \(\tau\) from
the parabolic of \(B\), and \((\pi_k\times\cdots\times\pi_1)_\omega\) is the
induction of \(\tau'\) from the parabolic of `B.reverse`.

If the first product is irreducible, the proposition says that the two
products are isomorphic.

## Relation to the source

Kaplan, Lapid and Zou, Proposition 5.2(5), says that for every genuine
representation \(\pi\) of finite length of the covered Levi of \(\beta\),
the parabolic induction \(i_\beta(\pi)\) and the induction
\(\bar i_\beta(\pi)\) from the opposite parabolic have the same
Jordan–Hölder multiset. They state the consequence for two factors: if
\((\pi_1\times\pi_2)_\omega\) is irreducible, then it is isomorphic to
\((\pi_2\times\pi_1)_\omega\). This file states that consequence for any
number of factors. It follows from Proposition 5.2(3) and (5) in the same
way. By (5.2), \((\pi_k\times\cdots\times\pi_1)_\omega\) is isomorphic to
\(\bar i_\beta((\pi_1\otimes\cdots\otimes\pi_k)_\omega)\). By (5), this
representation has the same Jordan–Hölder multiset as the irreducible
representation \((\pi_1\times\cdots\times\pi_k)_\omega\), so it is
irreducible and isomorphic to it.

The paper proves Proposition 5.2(5) as in the linear case, Bernstein,
Deligne and Kazhdan, Lemma 5.4(iii), using the Langlands classification
for finite central extensions of \(p\)-adic groups proved by Ban and
Jantzen. This file states neither that classification nor the
Jordan–Hölder comparison of Proposition 5.2(5).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §5.2 Proposition 5.2(3) and (5) with their proofs (pp. 1069–1070).
  [Journal article](https://doi.org/10.1090/ert/659)
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem
  for reductive \(p\)-adic groups*, J. Analyse Math. 47 (1986), 180–192,
  Lemma 5.4(iii), cited by Kaplan, Lapid and Zou for Proposition 5.2(5).
- D. Ban and C. Jantzen, *The Langlands quotient theorem for finite
  central extensions of \(p\)-adic groups*, Glas. Mat. Ser. III 48(68)
  (2013), 313–334, and its sequel, Glas. Mat. Ser. III 51(71) (2016),
  153–163, cited by Kaplan, Lapid and Zou for the Langlands
  classification in the covering case.
