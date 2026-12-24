# Positive Borels in pinned matrix dual groups

The definition `PinnedDualGroup.positiveBorelMatrices` gives the subgroup
of matrices of complex points of the Borel determined by the pinning.
The choice of sign puts the pinned simple root maps in this subgroup.

The comparison follows the conventions of Langlands and Shelstad,
*On the definition of transfer factors*, §§2.6.1–2.6.2 (p. 19 of the
PDF). In §2.6.1 the conjugator of the dual splittings may be chosen
fixed by the action. In §2.6.2 a change of Borel containing the original
torus changes its identification on the dual side by a Weyl element.
Here the base records the original Borel choice. We construct a Borel
subgroup scheme on the dual side and track its matrix image alongside
that Weyl element.

## The positive Borel

For a split pinning \(p\) over a field \(k\), let \(\nu\) be
`p.positiveCocharacter` in `Langlands.GroupScheme.Reductive.SplitBorelCell`.
Its pairing with each root is a fixed positive multiple of the height
of the root. The [principal Borel](../../Ngo/PrincipalBorel.md) and its inclusion are
`Langlands.Ngo.principalBorel p` and `Langlands.Ngo.principalBorelHom p`.
The latter inclusion represents the dynamic parabolic \(P_G(\nu)\)
by `Dynamic.Affine.isRepresentedBy_parabolicHom`.

The first two conclusions of `Langlands.Ngo.principalBorelIdentification`
give geometricity and the Borel pair with the pinned torus. The former
persists under extension of the base field by
`IsGeometricBorelSubgroup.baseChange`, using the connected reductivity
of the pinned group. Its first projection is the Borel property for the
pulled-back inclusion. The Borel pair supplies a factorization of the
torus inclusion through `Langlands.Ngo.principalBorelHom p`.

For each positive root the strict
pairing inequality places its full root subgroup in the contracted
unipotent subgroup, hence in the parabolic. The resulting inclusion
`rootSubgroup_le_positiveBorel` holds on every test scheme.

## Transport

A pinned isomorphism \(\varphi\colon p\to q\) preserves the signs of the
root pairings by `SplitPinning.Iso.positiveCocharacter_nonneg_iff`
in `PinnedDynamicTransport`. `relativeRootSignInclusions` in both
directions identifies the parabolic of the transported cocharacter with
the target positive parabolic. The two inclusions representing the same
subgroup functor give `positiveBorelIso`. Its square commutes as a square
of group schemes, and `map_positiveBorelHom` specializes it to points.

For a pinned dual group \(D\), write \(B_D\) for
`D.positiveBorelMatrices`. This subgroup lies in the dual fibre. The
factorization of the torus inclusion and the positive root subgroup
inclusions put \(j(t)\) and every \(x_a(c)\) for simple \(a\) in \(B_D\).
`positiveBorelMatrices_eq_range` computes \(B_D\) from the source of
any pinned isomorphism to the pinning of \(D\). Surjectivity here
follows by applying the inverse Borel isomorphism to complex points.

For `IsTransport D D' g ω φ` the isomorphism goes from the pinning of
\(D'\) to that of \(D\). The matrix identity in `IsTransport` therefore
gives \(B_{D'}=g B_D g^{-1}\). Applying the same range calculation to
the pinned automorphisms in `IsPinnedWeilSection` gives
\(s(w)B_Ds(w)^{-1}=B_D\).

## Criterion for a common section

`IsPinnedWeilSection.torusComparison_iff` and `relatedPinnings_iff`
take `PinnedDualGroup.SplittingConjugacyStatement` as an explicit
hypothesis. The two pinnings must belong to the same matrix L-group,
use the same split pairing, and admit the same pinned Weil section.
The required test is that there exist \(g_0\) in the dual fibre and
\(\omega_0\) in the Weyl group such that for all \(t\)

\[
 j'(t)=g_0\,j(\operatorname{weylOnDual}(P,\omega_0,t))\,g_0^{-1}.
\]

Conjugacy of compatible splittings supplies a possibly different
\(g,\omega\) and a pinned isomorphism. The same \(g\) commutes with
the section and transports the Borel, torus and simple root maps with
the base change prescribed by \(\omega\). Commutation gives the section
identity of `RelatedPinnings`. Conversely, its torus identity already
gives the test. No assertion is made about unrelated identifications
of the two tori.
