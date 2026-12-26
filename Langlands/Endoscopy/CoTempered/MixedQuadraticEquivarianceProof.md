# Quadratic Galois equivariance on local L-parameters for the general linear group: proof

The theorem `quadraticLClassEquivariance` proves `QuadraticLClassEquivarianceStatement`
of `Langlands.Endoscopy.CoTempered.MixedQuadraticEquivariance`. Let `E/F` be a quadratic
extension of `p`-adic fields with a quadratic Weil lift `s`, and let `σ` be the
nonidentity continuous `F`-automorphism of `E`. Let `c` be a full geometric
correspondence over `E`. Write `α = GeometricColumn.conjugation s`, an automorphism of
the Weil group `W_E`. Suppose the L-parameters `φ` and `φ^σ = changeWeil α φ` of rank `N`
correspond under `c` to irreducible representations `A` and `B` of `GL_N(E)`. Then
`A ∘ σ` (with `σ` applied entrywise) is equivalent to `B`.

The proof assembles the correspondence from its supercuspidal part and compares
Langlands heads.

## Supercuspidal part and block labels

1. `MixedOperators.assemblyOfFull` writes `c` as the assembly of a supercuspidal
   correspondence `c₀` over `E`.
2. `BlockLabel.exists_label` decomposes the geometric Weil–Deligne class of `φ` as a sum
   of special blocks `⊕_i τ_i ⊗ Sp(m_i + 1)`, with `τ_i` irreducible of dimension
   `d_i + 1`. Its label is the multisegment `multisegmentOf K c₀ τ m` (here `K` is `E`
   viewed as a `p`-adic field).
3. `isBlockSum_changeWeil` of `Langlands.Endoscopy.CoTempered.MixedQuadraticWeilConjugation`,
   applied with `GeometricColumn.localNormCharacter_conjugation s`, decomposes the class
   of `φ^σ` as `⊕_i (τ_i ∘ α) ⊗ Sp(m_i + 1)`. The label is the multisegment built from
   the conjugated blocks `τ_i ∘ α` and the same lengths.
4. `BlockLabel.head` makes `A` a Langlands head of the first multisegment and `B` a
   Langlands head of the second.

## The two multisegments

Let `e = s.cyclicStep.galoisAutomorphism s.galoisElement`, the automorphism of `E` over
`ℚ_p` given by the Galois element of the lift. The theorem `multisegmentOf_conjugation`
says that the multisegment of the conjugated blocks is the pullback of the first
multisegment along `e`, segment by segment (`Classification.segmentFieldPullback`). For
each block, the restriction of `τ_i` along `α` is the Library's `weilConjugate`, and
`Henniart.Extension.galoisConjugate_of_isSupercuspidalCorrespondence` (the Galois
equivariance of the supercuspidal correspondence for the cyclic step `s.cyclicStep`)
gives

`c₀(τ_i ∘ α) = galoisConjugate(galoisElement)(c₀ τ_i)`.

The right side is by definition the field pullback of supercuspidal classes along `e`,
which `Classification.classFieldPullback_apply` identifies with
`Classification.classFieldPullback e`. Unfolding `segmentOf`, `cuspidalDatumOf` and the
segment and cuspidal pullbacks then gives equality of the segments. Both multisegments
are multisets of lists `List.ofFn`, and these lists agree entrywise.

## Comparison of heads

`Classification.isLanglandsHead_fieldPullback e` of
`Langlands.Representation.Classification.MultisegmentFieldPullback` makes the pullback of
`A` along `canonicalGLFieldEquiv e N` a Langlands head of the pulled-back multisegment.
By step 4 and `multisegmentOf_conjugation`, `B` is a Langlands head of the same
multisegment. The classification of Langlands heads by multisegments
(`Classification.multisegmentHeadClassification`, Rodier's form of the Zelevinsky
classification) therefore gives an isomorphism between the pullback of `A` and `B`.

Finally, `entrywiseAut σ N` and `canonicalGLFieldEquiv e N` are the same homomorphism of
`GL_N(E)`. On every matrix entry `e` acts as `σ`, because the Galois element acts on `E`
as its unique nonidentity `F`-automorphism (`QuadraticWeilLift.galoisElement_apply`).
`SmoothRep.equivOfIso` turns the isomorphism into the required equivalence of
representations.
