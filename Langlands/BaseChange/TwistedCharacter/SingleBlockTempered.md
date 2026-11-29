# Essential temperedness of a one-block standard module

The module `Langlands.BaseChange.TwistedCharacter.SingleBlockTempered` proves two results
for `GL_n` over a field `E` presented as a `PadicField` with topological data `T`, in the
namespace `Langlands.BaseChange`.

## `singleBlockStandard_isEssentiallyTempered`

For a tempered Langlands datum `d : T.TemperedLanglandsDatum n` whose block shape has exactly
one block (`d.shape.length = 1`), the standard module `d.standardModule` is essentially
tempered (`T.IsEssentiallyTempered`: some real power `|det|^(-s)` twists it to a tempered
action).

Proof. `singleBlockNormalizedProductEquiv` identifies the standard module with its sole twisted
block, pulled back along the rank reindexing `GL_n(E) ≃ GL_{n₁}(E)` given by the equality
`n₁ = n` of the block size with the rank. This reindexing is a homeomorphism and a group
isomorphism, so `isTemperedModCenter_comp_continuousMulEquiv` transports temperedness of the
untwisted block on the central quotient, for every Haar measure. The reindexing preserves the
determinant norm, so the pulled-back twist by `|det|^{e}` (with `e = d.exponent i`) is the twist
by `|det|^{e}` on `GL_n(E)`. The tempered action twisted by `|det|^{e}` is essentially
tempered, and essential temperedness transfers to the standard module along the equivalence
(`isEssentiallyTempered_iff_of_equiv`).

## `isTempered_of_essentiallyTempered_of_unitaryCentralCharacter`

Let `0 < n` and let `ρ` be an essentially tempered representation of `GL_n(E)` on a space with
a nonzero vector, with a central character `χ` (`HasCentralCharacterRep ρ χ`) of absolute value
`1`. Then `ρ` is tempered (`T.IsTempered ρ`).

Proof. Write `ρ₀ = |det|^{-s} ρ` for the tempered twist. Its unitary central character `c` acts
on a nonzero vector `x`. At the scalar matrix of a uniformizer `ϖ`, comparing
`|det(ϖ)|^{-s} χ(ϖ) x = c(ϖ) x` and taking absolute values gives
`|ϖ|^{n · (-s)} = 1`, since `|χ(ϖ)| = |c(ϖ)| = 1`. The normalized absolute value of `ϖ` lies
strictly between `0` and `1` (the residue field has more than one element), so `n · (-s) = 0`,
and `n > 0` gives `s = 0`. The twist by `|det|^0` is the identity, so `ρ` is tempered.

## Sources

`singleBlockStandard_isEssentiallyTempered` carries out the last step of the one-block argument
in G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), II.5.8 (printed p. 106: the Langlands
partition is `α′ = (n)`), and in J. Arthur, L. Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula* (1989), Chapter 1, proof of Lemma 2.11 (printed p. 19:
"Therefore M = G, and Π is essentially tempered"). In both sources a one-block Langlands datum
gives an essentially tempered representation.

`isTempered_of_essentiallyTempered_of_unitaryCentralCharacter` is the Library's own argument
from a unitary central character, carried out by the scalar uniformizer comparison above.
Neither source states it in this form. Arthur–Clozel conclude σ-discreteness only up to a
twist by a character. Henniart–Lemaire II.4.7 (printed p. 89) contains a related criterion: an
essentially σ-discrete representation `ω_E Π′`, with `Π′` a σ-discrete series, is a σ-discrete
series exactly when the character `ω` of `F^×` is unitary (here `ω_E = ω ∘ N_{E/F}`).
