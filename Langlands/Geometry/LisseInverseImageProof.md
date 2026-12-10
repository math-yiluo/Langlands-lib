# Inverse image of lisse reduction systems

`lisseInverseImage` proves `LisseInverseImageStatement` (module
`Langlands.Geometry.LambdaAdicComparisonInputs`). The statement says the
following. Let \(\mathcal O\) be a local ring and \(f\colon X\to Y\) a morphism
of schemes. Let \(L\) be a lisse reduction system on \(Y\), in the sense of
`IsLisseReductionSystem` (module `Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz`).
Then the composite \(L\) followed by the étale inverse image `inverseImage f 𝒪`
is again a lisse reduction system, now on \(X\).

`IsLisseReductionSystem` has two clauses, and the proof checks each.

## Local triviality

Fix a level \(n\) and a point \(x\in X\). Apply the first clause for \(L\) at
\(f(x)\). This gives an étale \(U\to Y\) whose image contains \(f(x)\), a rank
\(r\), and an isomorphism \(e\) from the restriction of \(L_n\) to \(U\) to the
constant sheaf with value \((\mathcal O/\mathfrak m^{n+1})^r\).

The étale neighbourhood of \(x\) is the base change
\(U\times_Y X\to X\), which is étale. Its image contains \(x\) by
`Scheme.Pullback.exists_preimage_pullback` (Mathlib). The isomorphism over it
is the composite of these isomorphisms:

1. `inverseImageIsoRestriction`: restriction to an étale scheme is the
   inverse image along the structure map;
2. `inverseImageComp` and `inverseImageCongr`, together with the
   commutativity of the pullback square. They identify the inverse image of
   \(L_n\) to \(U\times_Y X\) along \(X\) with its inverse image along \(U\);
3. the inverse image along \(U\times_Y X\to U\) of `inverseImageIsoRestriction`
   followed by \(e\);
4. `inverseImageConstantIso`: inverse image takes a constant sheaf to the
   constant sheaf with the same value.

## Stalk transitions

Fix a separably closed field \(\Omega'\), a geometric point
\(x\colon\operatorname{Spec}\Omega'\to X\) and a level \(n\).

The proof first defines `inverseImageSheafFiberIso`. It is a natural
isomorphism between the stalk at \(x\) of the inverse image along \(f\) and the
stalk at the composite geometric point \(f\circ x\). It is built from two
pieces:

- `inverseImageStalkIso` (module
  `Langlands.Shimura.Coefficients.SiteInverseImageTorsorProduct`). It uses the
  adjunction `inverseImageAdjunction f 𝒪` and the fact that \(f\) preserves
  étale covers (`Scheme.Hom.coverPreserving_etale`). It says that the stalk
  of an inverse image at a point is the stalk at the pushed-forward point.
- `GrothendieckTopology.Point.sheafFiberIso`, applied to
  `Scheme.pointSmallEtaleComapIso f x` (both from the Weil Conjectures
  package). It identifies that pushed-forward point with the point of the
  small étale site defined by \(f\circ x\).

Naturality of this isomorphism (`NatIso.naturality_2`) writes the stalk
transition at \(x\) of the inverse-image system as a composite
\(e_B^{-1}\circ t\circ e_A\). Here \(t\) is the stalk transition of \(L\) at
\(f\circ x\), and \(e_A\), \(e_B\) are the linear equivalences given by the
isomorphism at levels \(n+1\) and \(n\). The second clause for \(L\) at
\(f\circ x\) says that \(t\) is surjective with kernel
\(\mathfrak m^{n+1}\cdot\top\). Composing with linear equivalences keeps
surjectivity. The kernel of the composite is the preimage of
\(\mathfrak m^{n+1}\cdot\top\) under \(e_A\). The auxiliary lemma
`comap_equiv_smul_top` says that a linear equivalence pulls \(I\cdot\top\)
back to \(I\cdot\top\), for any ideal \(I\).
