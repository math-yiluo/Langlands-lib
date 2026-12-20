# Comparing the maximal compact indices

For a torus \(T\) over a nonarchimedean local field write \(K_T\)
for the common kernel of the norms of rational characters and \(P_T\)
for `torusPositive`. These are the maximal compact subgroup and the
positive subgroup used in `ReductionHaar`. Converting a volume of
\(P_T\) to the volume of \(K_T\) introduces the index \([K_T:P_T]\).

`TorusIndexStatement` compares this factor over two local fields \(F,L\)
with tame frames over one finite residue field \(k\). Their two
geometric character lattices are identified with a common finitely
generated abelian group \(X\). An absolute Galois element on one side
is related to one on the other if a single tame operator is realized by
both. Suppose every element on either side has a partner, and every
related pair acts in the same way on \(X\). Then
\[
  [K_T:P_T]=[K_U:P_U].
\]

The hypotheses are the action comparison in `RegularChartComparison`
after incorporating its Levi Weyl element in the second chart.
The statement concerns the full compact quotient, including any
components. Its motivation is the description of the reduction of a
torus and the associated volume convention in Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.2–2.3 and
§3.1.1, formula (1). The comparison for the specified tame frames
is a derived assertion.
