# Unramified determinant twists of principal series and of block products

The module `Langlands.Representation.Unramified.UnramifiedTwistHecke` treats twists
by `χ_u ∘ det`, where `F` is a p-adic field, `u : ℂˣ`, and `χ_u` is the unramified
character of `F^×` with `χ_u(ϖ) = u`. In the Library this twisting character of
`GL_n(F)` is `T.determinantUnramifiedCharacter n u`, for a topological datum `T` of
`F`. The module shows the following.

- Twisting commutes with normalized block induction.
- The twist of the unramified principal series of a tuple `z` is the principal
  series of the tuple `u • z`, with entries `u * z j`.
- Twisting preserves the subquotient relation.

From these and the module `ProductInducedHecke`, it computes the standard
spherical Hecke operators on the `GL_(r+1)(O_F)`-fixed vectors of any smooth
subquotient of a normalized induction of twisted blocks. The result is the
standard Hecke scalar of the sum of the scaled block spectra.

Throughout, `IsSubquotientOf ρ π` places the larger representation first: `π` is
a quotient of a subrepresentation of `ρ`. The block shape
`⟨k, fun i => m i + 1, _, hm⟩` of `GL_(r+1)` has blocks of sizes `m i + 1`, with
`hm : ∑ i, (m i + 1) = r + 1`.

## Declarations

### Twisting and block induction (any topological datum `T`)

- `determinantUnramifiedCharacter_leviEmbedding` and
  `determinantUnramifiedCharacter_parabolic` give the value of `χ_u ∘ det` on a
  block-diagonal element, and on an element of the upper block parabolic. In each
  case it is the product of the values of `χ_u ∘ det` on the Levi blocks.
- `nonempty_twist_productEquiv`: for any block shape `B` and any representations
  `σ i` of the blocks, there is an equivalence
  `twist (χ_u ∘ det) (T.normalizedProductInduced B σ) ≃
   T.normalizedProductInduced B (fun i => twist (χ_u ∘ det) (σ i))`.
  The left twist is by the character of `GL_n`; the twist of each block is by
  the character of `GL_(B.size i)`. Smoothness is not assumed.

### Subquotients (any group `G`)

- `Langlands.Automorphic.StableTwist.isSubquotientOf_twist`: if `π` is a subquotient of `ρ`, then `twist ψ π` is a
  subquotient of `twist ψ ρ`, for every character `ψ : G →* ℂˣ`.

### Principal series (canonical topological datum of `F`)

- `twist_characterRepresentation_character`: twisting the one-dimensional
  representation of `GL_1(F)` given by the unramified character with uniformizer
  value `z` by `χ_u ∘ det` gives the one with uniformizer value `u * z`. The two
  sides are equal as representations.
- `nonempty_twist_principalSeriesOfTuple_equiv`: there is an equivalence
  `twist (χ_u ∘ det) (principalSeriesOfTuple F z) ≃
   principalSeriesOfTuple F (fun j => u * z j)`.
- `isSubquotientOf_principalSeriesOfTuple_twist`: if `principalSeriesOfTuple F z`
  has `σ` as a subquotient, then `principalSeriesOfTuple F (fun j => u * z j)` has
  `twist (χ_u ∘ det) σ` as a subquotient.
- `isSmooth_twist_determinantUnramifiedCharacter`: a twist of a smooth
  representation by `χ_u ∘ det` is smooth.

### Hecke scalars on products of twisted blocks

- `twistedBlockSpectrum m hm u s` is the spectrum of `GL_(r+1)` whose multiset
  is `∑ i, (Eigenvalues.scale (u i) (s i) : Multiset ℂˣ)`. Here
  `Eigenvalues.scale (u i) (s i)` multiplies every eigenvalue of the block
  spectrum `s i` by `u i`. The spectrum is `blockSpectrum` of the scaled block
  spectra, and `coe_twistedBlockSpectrum` records its multiset.
- `cornerAction_of_isSubquotientOf_twistedProductInduced`: let each smooth `σ i`
  be a subquotient of `principalSeriesOfTuple F (z i)`. Let `π` be a smooth
  subquotient of the normalized induction of the twists
  `twist (χ_(u i) ∘ det) (σ i)`. Let `t` be a spectrum whose multiset is the sum
  of the multisets of `Eigenvalues.scale (u i) (Eigenvalues.ofTuple (z i))`. Then
  for every `i : Fin (r + 2)` and every `GL_(r+1)(O_F)`-fixed vector `v` of `π`,
  the operator `Hecke.cornerAction … (standardHeckeElement F r i)` sends `v` to
  `standardHeckeScalar F t i • v`.
- `cornerAction_of_isSubquotientOf_twistedProductInduced_of_hasSphericalSpectrum`
  gives the same conclusion when the blocks are objects `σ i`, that is irreducible
  admissible representations of `GL_(m i + 1)(F)`, with spherical spectra `s i`
  (`HasSphericalSpectrum F (σ i) (s i)`). Here `t` has multiset
  `∑ i, (Eigenvalues.scale (u i) (s i) : Multiset ℂˣ)`.
- `cornerAction_of_isSubquotientOf_twistedProductInduced_eq_twistedBlockSpectrum`
  is the previous statement with `t = twistedBlockSpectrum m hm u s`.

No irreducibility or admissibility of `π` is assumed. The module does not assume
that `π` has a nonzero fixed vector either.

## Proof

1. `χ_u ∘ det` on the Levi and the parabolic. The determinant of a block-diagonal
   element is the product of the block determinants, by
   `Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding`. The
   determinant of an upper block parabolic element is the product of the
   determinants of its Levi projections, by
   `Classification.CuspidalProductContragredient.determinant_parabolic`. Since
   `χ_u` is a homomorphism, it takes these products to products.
2. `nonempty_twist_productEquiv`. Restricted to the Levi, `χ_u ∘ det` is a smooth
   Levi character whose `i`th coordinate is `χ_u ∘ det` on `GL_(B.size i)`, by
   step 1. So `χ_u ∘ det` of the external tensor product is the external tensor
   product of the block twists, by `Induction.SmoothCharacter.external_coordinate_twist`. On
   the parabolic, step 1 shows that the twisted covariance action equals the
   covariance action of the twisted blocks; the two scalars commute with the
   half-modulus scalar. The equivalence is the smooth-induction twist
   equivalence `Induction.smoothInductionTwistEquiv`, followed by the equivalence
   `Induction.smoothInducedEquiv` induced from that equality.
3. `Langlands.Automorphic.StableTwist.isSubquotientOf_twist`. A subrepresentation of `ρ` is a subrepresentation of
   `twist ψ ρ` on the same submodule. The same linear surjection intertwines the
   twisted actions, because both sides are multiplied by the scalar `ψ g`.
4. `twist_characterRepresentation_character`. Twisting twice is twisting by the
   product (`twist_twist`). The product character sends `g` to
   `u ^ ord(det g) * z ^ ord(det g) = (u * z) ^ ord(det g)`.
5. `nonempty_twist_principalSeriesOfTuple_equiv`. The principal series of `z` is
   the normalized induction from the Borel shape of the characters of step 4.
   Apply step 2 with `B = borelShape r`, then `normalizedProductInducedEquiv` with
   the equalities of step 4.
6. `isSubquotientOf_principalSeriesOfTuple_twist`. Apply step 3 to the given
   subquotient relation. Then replace the twisted principal series by
   `principalSeriesOfTuple F (u • z)` along the inverse of the equivalence of
   step 5, using `WeylBranchPieces.IsSubquotient.of_equiv_left`.
7. Hecke scalars. The twisted blocks are smooth, by `isSmooth_twist_iff` (the
   character has open kernel, `isOpen_ker_determinantUnramifiedCharacter`). By
   step 6, each twisted block is a subquotient of
   `principalSeriesOfTuple F (u i • z i)`. Then
   `ProductInducedHecke.cornerAction_of_isSubquotientOf_productInduced` gives
   the scalar. The multisets agree by `Eigenvalues.scale_ofTuple`. For objects
   with spherical spectra, choose tuples `z i` enumerating `s i` from
   `HasSphericalSpectrum`.

## Provenance

Provenance: derived. Two standard facts are formalized here: twisting by a
character of the determinant commutes with parabolic induction, and twisting
an unramified principal series by an unramified character multiplies its
Satake parameters by the character's value at the uniformizer. The Hecke
conclusion then follows from `ProductInducedHecke`, whose sources are A. Borel,
*Automorphic L-functions* (Corvallis Part II, 1979), §§7.1–7.2 and §10.4, and
B. H. Gross, *On the Satake isomorphism* (1998), §3.

These facts serve as local input for C. Mœglin and J.-L. Waldspurger, *Le
spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3. On printed p. 647
(PDF p. 44) the image of the normalized intertwining operator `N(w_p, s)` is
identified as the induced representation `I(J_p, z(s))` of the Speh
representations `J_1, …, J_r`, twisted by `|det|^(z_1), …, |det|^(z_r)` with
`z = z(s)`. On printed p. 648 (PDF p. 45) the functions `A_p φ` are defined
with values `(A_p φ)(z(s))` in this induced representation. The character
`|·|^(z_i)` of `F^×` is unramified with value `q^(-z_i)` at the uniformizer, so it is `χ_(u_i)` with
`u_i = q^(-z_i)`. At a place where the local Speh blocks are subquotients of
unramified principal series, this module gives the Hecke scalars on the
spherical vectors of any subquotient of `I(J_p, z)`. This module does not prove
that the local Speh blocks are such subquotients.

Exact source identities:

- `borel-1979-automorphic-l-functions`, SHA-256
  `c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`.
- `gross-1998-satake-isomorphism`, SHA-256
  `9bd0077b2057edd32885e46fd38872f423a4d45fef6bec0aa181af32dee062b3`.
- `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
