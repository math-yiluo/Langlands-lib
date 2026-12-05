# Products in the reversed order for Kazhdan–Patterson covers

This file proves `KPReversedProductStatement`, Kaplan–Lapid–Zou
Proposition 5.2(3) for the Kazhdan–Patterson covers \(G_s\) of
\(\mathrm{GL}_s(F)\) with parameter \(c\):
\[
(\pi_k\times\cdots\times\pi_1)_\omega
\;\cong\; i_{w_0(\beta)}\bigl({}^{w_0}(\pi_1\otimes\cdots\otimes\pi_k)_\omega\bigr)
\;\cong\; \bar i_\beta\bigl((\pi_1\otimes\cdots\otimes\pi_k)_\omega\bigr).
\]
Here \(\beta\) is a nonempty block shape \(B\) of \(r\), \(w_0(\beta)\) is
the reversed shape `B.reverse`, \(\pi_1,\dots,\pi_k\) are irreducible
genuine representations of the covers of the blocks, \(\tau\) is a
metaplectic tensor product of \((\pi_1,\dots,\pi_k)\) on the covered Levi
of \(B\) and \(\tau'\) one of \((\pi_k,\dots,\pi_1)\) on the covered Levi of
`B.reverse`, both in the sense of `IsGenuineMetaplecticTensorProduct` and
for the same character \(\omega\) of the centre of \(G_r\). The theorem is
`kpReversedProduct`. It has two conclusions:

- for every lift \(g\) of the block reversal matrix `B.reverseMatrix F`,
  \(\tau\) is isomorphic to the conjugate \({}^g\tau'\colon x\mapsto
  \tau'(g^{-1}xg)\);
- the normalized induction of \(\tau'\) along the standard parabolic of
  `B.reverse` is isomorphic to the normalized induction of \(\tau\) along
  the parabolic opposite to the standard parabolic of \(B\).

## Source

Kaplan, Lapid and Zou prove (5.2) on p. 1069. The first isomorphism comes
from their Proposition 4.13 (p. 1067) applied to the longest Weyl element:
conjugating a metaplectic tensor product by \(w_0\) gives a metaplectic
tensor product of the reversed family. The second comes from
\(P_\beta^-=w_0P_{w_0(\beta)}w_0^{-1}\). The Lean proof follows this
route. In place of Proposition 4.13 it uses the conjugation of metaplectic
tensor products by a lift of the block reversal matrix, together with the
uniqueness of metaplectic tensor products with given blocks and central
character.

## The Lean proof

The topology of \(G_r\) is the one given by its local splitting data.

**First conclusion.** Let \(g\) be a lift of `B.reverseMatrix F` and let
`hgM` be the membership relation between the covered Levi subgroups that
the statement supplies with it.

1. `isGenuineMetaplecticTensorProduct_reverseConjugate` (module
   `KPProductIrreducibilityCriterionProof`) shows that \({}^g\tau'\) is a
   metaplectic tensor product of \((\pi_1,\dots,\pi_k)\) on the covered
   Levi of \(B\) for the comparison \(m\) and the character \(\omega\). In
   that theorem \({}^g\tau'\) is the pullback of \(\tau'\) along the
   topological isomorphism `Aubert.General.conjugationEquiv g hgM`, taken
   in the category of genuine representations
   (`GenuineSmoothRep.pullbackFunctor`). Its underlying smooth
   representation is `(Aubert.General.conjugationFunctor g hgM).obj τ'.obj`.
2. `nonempty_iso_of_isGenuineMetaplecticTensorProduct` (module
   `KPTensorUniqueness`) gives an isomorphism between \(\tau\) and this
   conjugate, as two metaplectic tensor products of the same irreducible
   block representations with the same central character. Its hypotheses
   for the Kazhdan–Patterson covers are:
   - \(0<r\), from \(0<\) `B.length` \(\le r\) (`BlockShape.length_le`);
   - the torus law of \(G_r\) and of the block covers \(G_{r_i}\),
     `kpHilbertFamily_diag` (module `KPFiniteBlockComparisons`);
   - skew-symmetry of the Hilbert pairing and the fact that its radical
     consists of the \(n\)-th powers, `kpHilbertPairing_skew` and
     `kpHilbertPairing_radical` (same module);
   - irreducibility of each \(\pi_i\), a hypothesis of the statement.
3. The inclusion functor of genuine representations into smooth
   representations maps this isomorphism to the required isomorphism
   \(\tau\cong{}^g\tau'\) of smooth representations.

**Second conclusion.** Take for \(g\) the image of `B.reverseMatrix F`
under the section of the cover (`sectionMap`), whose projection is the
block reversal matrix by definition. The Levi subgroups of the covered
standard parabolic of `B.reverse` and of the covered opposite parabolic of
\(B\) are the Levi preimages of `B.reverse` and of \(B\). The relation
`hgM` for them follows from `kpReverseLevi_mem_iff` (module
`KPCoverParabolicReversal`) applied to \(g^{-1}xg\), since
\(g(g^{-1}xg)g^{-1}=x\). The first conclusion for this \(g\) gives
\(\tau\cong{}^g\tau'\), and `kpOppositeInductionReversal` (module
`KPOppositeInductionReversal`) turns it into the isomorphism between the
normalized induction of \(\tau'\) along the standard parabolic of
`B.reverse` and the normalized induction of \(\tau\) along the opposite
parabolic of \(B\).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §4.2 Proposition 4.13 (p. 1067) and §5.2 Proposition 5.2(3) with its
  proof (p. 1069).
  [Journal article](https://doi.org/10.1090/ert/659)
