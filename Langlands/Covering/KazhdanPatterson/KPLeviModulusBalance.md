# Modulus balance on an orbit preserving the source Levi

Use the source and target relative parabolics \(P=M\ltimes U\) and
\(Q=L\ltimes V\) in the covered Levi. When the minimal permutation
underlying \(a\) carries each source block into a target block, write
\(R=M'\ltimes U'\) for the target parabolic intersection in \(L\) and
\(X=V\cap aPa^{-1}\). The equivalence \(c:M'\simeq M\) is inverse
conjugation. In `kpLevi_survivorModulusBalance`, \(\delta_W\) denotes
the Haar scaling character for conjugation on \(W\). The proof gives,
for \(l\in R\),

\[
  \delta_V(l)\,\delta_U(c(\operatorname{pr}_{M'} l))
  =\delta_X(l)^2\,\delta_{U'}(l).
\]

On \(M'\) the characters factor through the linear block Levi,
since the central kernel acts trivially. The diagonal comparison
uses the generation of a linear block Levi by diagonal and block
elementary matrices, with a block elementary matrix a commutator
with a diagonal matrix. On a diagonal lift,
`kpClosedNormalizerCharacter_eq_entryProduct` and its relative
variant compute the four moduli. `leviRadical_entryProduct_balance`
checks the equality of the resulting products. On \(U'\) all the
characters are one. This follows from compact containment for the
conjugation characters and from the trivial Levi projection for
the source character. The semidirect decomposition gives the
identity on \(R\).

In the orbit induction comparison, the factor
\(\delta_V^{-1/2}(\delta_V/\delta_X)\delta_U^{1/2}\) therefore equals
\(\delta_{U'}^{1/2}\). This is the type A calculation of the
normalization in Bernstein–Zelevinsky §6.4, printed p. 469 (PDF p. 30),
as applied to covers in Kaplan–Szpruch §3, printed p. 4369 (PDF p. 8).
The retained source identifiers and fingerprints are recorded in
[Cuspidal geometric lemma inside a covered standard Levi](KPLeviCuspidalGeometricLemmaProof.md).
