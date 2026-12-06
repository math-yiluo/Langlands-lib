# Counting finite sets of cosets under a Haar scaling

Let \(J\) be a compact open subgroup of a topological group \(U\), let
\(q\colon U\to U/J\) be the left-coset map, and let \(\mu\) be left Haar
measure on the Borel \(\sigma\)-algebra of \(U\). Suppose a homeomorphism \(e\) of \(U\) satisfies
\(e_*\mu=c\mu\). If \(A\subseteq U/J\) is finite and
\(e^{-1}(q^{-1}(A))=q^{-1}(B)\), then \(B\) is finite and
\(\lvert B\rvert=c\lvert A\rvert\).
`CompactOpenQuotientCountStatement` expresses the equality in the extended
nonnegative reals.

The statement follows from two properties of compact open subgroups.
Every left coset is compact and has measure \(\mu(J)\), and a compact set
has finite image in the discrete quotient \(U/J\). This is the counting
step when applying the regular orbital-integral argument to a Hecke
function on a level quotient. The comparison of ordinary and orbital
integrals comes from Cartier, *Representations of \(p\)-adic groups:
a survey*, §4.1–4.2, in *Automorphic Forms, Representations and
\(L\)-Functions*, Part 1, Proc. Sympos. Pure Math. 33 (1979),
printed pp. 146–149.

`CompactOpenQuotientCountFormula` is the underlying proposition about the two finite coset sets. `CompactOpenQuotientCountStatement` specializes it to a topological group with its Borel measurable structure.
