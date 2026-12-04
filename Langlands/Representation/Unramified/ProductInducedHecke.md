# Standard Hecke scalars on subquotients of products of spherical blocks

The module `Langlands.Representation.Unramified.ProductInducedHecke` computes the
action of the standard spherical Hecke operators on the `GL_(r+1)(O_F)`-fixed
vectors of a smooth subquotient of a normalized block induction, for a p-adic
field `F`. The blocks are subquotients of unramified principal series. The
module does not assume that the subquotient is irreducible or admissible, or
that it has a nonzero fixed vector.

Throughout, `IsSubquotientOf ρ π` places the larger representation first: `π` is
a quotient of a subrepresentation of `ρ`. The block shape
`⟨k, fun i => m i + 1, _, hm⟩` of `GL_(r+1)` has blocks of sizes `m i + 1` with
`hm : ∑ i, (m i + 1) = r + 1`, and `F.canonicalNormalizedProductInduced` is the
normalized induction from the corresponding standard upper block parabolic.

## Declarations

- `blockSpectrum m hm s` is the spectrum (`Eigenvalues (r + 1)`) whose underlying
  multiset is the sum `∑ i, (s i : Multiset ℂˣ)` of the block spectra
  `s i : Eigenvalues (m i + 1)`; the cardinality condition follows from `hm`.
  `coe_blockSpectrum` records the underlying multiset. It is the multiset of
  eigenvalues of the block-diagonal sum of the block parameters.
- `isSubquotientOf_normalizedProductInduced`, for any topological datum `T` of
  `F` and any block shape: if each smooth `π i` is a subquotient of the smooth
  `ρ i`, then the normalized induction of the `π i` is a subquotient of the
  normalized induction of the `ρ i`.
- `exists_principalSeries_equiv_productInduced` (induction in stages): for tuples
  `z i : Fin (m i + 1) → ℂˣ` there is a tuple `Z : Fin (r + 1) → ℂˣ` whose
  multiset is the sum of the multisets of the `z i`, and an equivalence between
  `principalSeriesOfTuple F Z` and the normalized induction of the block
  principal series `principalSeriesOfTuple F (z i)`.
- `exists_isSubquotientOf_principalSeries_of_productInduced`: if each smooth
  `σ i` is a subquotient of `principalSeriesOfTuple F (z i)` and `π` is a
  subquotient of the normalized induction of the `σ i`, then `π` is a
  subquotient of `principalSeriesOfTuple F Z` for a tuple `Z` whose multiset is
  `∑ i, (Eigenvalues.ofTuple (z i) : Multiset ℂˣ)`.
- `cornerAction_of_isSubquotientOf_productInduced`: under the same hypotheses,
  with `π` smooth, let `t` be a spectrum whose multiset is that sum. For every
  `i : Fin (r + 2)` and every `GL_(r+1)(O_F)`-fixed vector `v` of `π`, the
  double-coset operator `Hecke.cornerAction … (standardHeckeElement F r i)` sends
  `v` to `standardHeckeScalar F t i • v`.
- `cornerAction_of_isSubquotientOf_productInduced_of_hasSphericalSpectrum`: the
  same conclusion when the blocks are objects `σ i` (irreducible admissible
  representations of `GL_(m i + 1)(F)`) with spherical spectra `s i`, that is
  `HasSphericalSpectrum F (σ i) (s i)`, and `t` has multiset
  `∑ i, (s i : Multiset ℂˣ)`.
- `cornerAction_of_isSubquotientOf_productInduced_eq_blockSpectrum`: the previous
  statement with `t = blockSpectrum m hm s`.

The library module `ProductInducedSpectrum` proves the first two theorems above
as private lemmas, in order to compute the spherical spectrum of a subquotient
of a block induction. This module states them as public theorems with the same
proofs, and draws the Hecke-scalar conclusion for every smooth subquotient.

## Proof

1. `isSubquotientOf_normalizedProductInduced`. Write each `π i` as a quotient
   `q i : U i → π i` of a subrepresentation `U i` of `ρ i`. The subrepresentations
   are smooth by `isSmooth_of_injective`. Their inclusions induce an injection
   of normalized inductions, by `FiniteTensor.piTensorMap_injective` and
   `normalizedParabolicInducedMap_injective`. The quotient maps induce a
   surjection by `normalizedProductInducedMap_surjective`. The inverse of
   `Classification.JuxtaposedShuffle.rangeEquivOfInjective` followed by that
   surjection exhibits the induction of the `π i` as a quotient of the image of
   the induced injection.
2. `exists_principalSeries_equiv_productInduced`. Refine each block by its Borel
   shape. The inducing unramified characters of `GL_1(F)` act on `ℂ` and are
   smooth because `isOpen_ker_determinantUnramifiedCharacter` gives an open
   kernel. Reindex the tuples along `flattenBlockEquiv` and the equality of the
   flattened length with `r + 1` to obtain `Z`; reindexing the sums of singleton
   multisets gives the multiset identity. Transport shapes and character families
   along their equalities, apply `Parabolic.flattenedProductInducedEquiv`
   (induction in stages), and identify the inner inductions with the block
   principal series by `normalizedProductInducedEquiv`.
3. `exists_isSubquotientOf_principalSeries_of_productInduced`. Apply step 1 to
   the block subquotients `σ i` of `principalSeriesOfTuple F (z i)`, compose the
   two subquotient relations by `WeylBranchPieces.IsSubquotient.trans`, and
   transport the larger representation to `principalSeriesOfTuple F Z` along the
   equivalence of step 2 by `WeylBranchPieces.IsSubquotient.of_equiv_left`.
4. `cornerAction_of_isSubquotientOf_productInduced`. The multiset hypothesis on
   `t` and step 3 give `t = Eigenvalues.ofTuple Z`. Then
   `cornerAction_of_isSubquotientOf` from `SphericalSpectrumUniquenessProof`,
   which computes the standard Hecke operators on the fixed vectors of any
   smooth subquotient of `principalSeriesOfTuple F Z`, gives the scalar.
5. For objects with spherical spectra, choose the tuples `z i` enumerating the
   `s i` from `HasSphericalSpectrum` and apply step 4; the multiset of
   `blockSpectrum m hm s` is the required sum by `coe_blockSpectrum`.

## Provenance

Provenance: derived. The ingredients are standard:

- Armand Borel, *Automorphic L-functions* (Corvallis Part II, 1979), sections
  7.1-7.2, printed pages 38-39 / PDF pages 47-48, and section 10.4, printed
  pages 44-45 / PDF pages 53-54: the spherical Hecke algebra acts on a class-one
  constituent of the unramified principal series of Satake class `t` through
  the character given by `t`.
- Benedict H. Gross, *On the Satake isomorphism* (1998), section 3, (3.3)-(3.4)
  and (3.14), PDF pages 6 and 8: the Satake transform of the `i`th standard
  double coset is `q^(i(n-i)/2)` times the trace of the `i`th exterior power,
  which is the Library's `standardHeckeScalar`.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981), proof of Theorem (4.4),
  printed p. 809 (PDF p. 34): the semisimple conjugacy class attached to the
  unramified component of a representation induced from unramified blocks with
  classes `A_j` is the block direct sum `⊕_j A_j`. In the present module this
  is the statement that the multiset of `blockSpectrum m hm s` is the sum of the
  block multisets.

The two formal steps of the proof, exactness of normalized product induction on
subquotients and induction in stages from block principal series, are proved
in this module (`isSubquotientOf_normalizedProductInduced` and
`exists_principalSeries_equiv_productInduced`); they repeat the arguments of
private lemmas of the Library module `ProductInducedSpectrum`.

The result is the local input for the Hecke eigenvalues of the residual
spectrum of `GL_n` in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3. On printed p. 647 (PDF p. 44) the image
of the normalized intertwining operator `N(w_p, s)` is identified as the induced
representation `I(J_p, z(s))` of the product of the Speh representations
`J_1 ⊗ ⋯ ⊗ J_r` twisted by `z(s)`. On printed p. 648 (PDF p. 45) the functions
`A_p φ` are defined with values `(A_p φ)(z(s))` in this induced
representation. At a place where the cuspidal data are unramified, the local
Speh blocks are subquotients of unramified principal series; when that is
supplied, this module gives the Hecke scalars on the spherical vectors of any
subquotient of the local induced representation. This module does not prove
that fact about the local Speh blocks.

Exact source identities:

- `borel-1979-automorphic-l-functions`, SHA-256
  `c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`.
- `gross-1998-satake-isomorphism`, SHA-256
  `9bd0077b2057edd32885e46fd38872f423a4d45fef6bec0aa181af32dee062b3`.
- `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
- `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
