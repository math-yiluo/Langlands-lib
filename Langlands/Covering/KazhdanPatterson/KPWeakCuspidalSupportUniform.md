# Weak cuspidal supports over cuspidal data with blocks of equal size

Kaplan, Lapid and Zou, §5.4 (printed pp. 1070–1071), attach to an irreducible genuine
representation `π` of a cover of `GL_r(F)` a cuspidal pair `(G_β, ρ)`, unique up to
association, with `π ↪ i_β(ρ)` (Proposition 5.6). Writing `ρ = (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω`, the
*weak cuspidal support* of `π` is the multiset `WCusp(π) = [ρ₁] + ⋯ + [ρₖ]` of weak
equivalence classes; that it is well defined uses the uniqueness of the cuspidal pair up to
association and the fact that a metaplectic tensor product determines its factors up to weak
equivalence.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

The Library defines the predicate `IsKPWeakCuspidalSupport π S` (module
`KPWeakCuspidalSupport`): `S` arises as `[ρ₁] + ⋯ + [ρₖ]` from *some* quasicuspidal datum
whose normalized induction contains `π`. This module proves that the multiset is unique when
one of the data of `π` has blocks all of the same size `d`. That covers the cases in which
weak cuspidal supports are computed below Proposition 7.4 of the source: a single cuspidal
representation (one block) and products of segment representations of one cuspidal line
(all blocks of the size of the cuspidal representation).

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`; the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, written `𝒢 s` in the Lean file;
`D s` gives it the topology of a local split extension, and `ε` is a faithful character of
`rootsOfUnity n F`. The uniform block shape `(d, …, d)` with `k` blocks is
`BlockShape.uniform k d hd`, a shape of `k * d`.

## Declarations

- `conjugationFunctorCongrIso`: transport of a smooth representation of a subgroup by
  conjugation (`Aubert.General.conjugationFunctor`) along two equal elements gives
  isomorphic representations.
- `KPTensorFactorsFor hn hA K H c D ε`: for every block shape `B`, if one genuine
  representation `τ` of the covered Levi of `B` is a metaplectic tensor product both of
  irreducible `π i` and of irreducible `π' i` (for any comparison data `m`, `m'` and
  characters `ω`, `ω'`), then `kpWeakClassOf (π i) = kpWeakClassOf (π' i)` for every block
  `i`. It is the body of the Library statement `KPMetaplecticTensorProductFactorsStatement`
  for one family of cocycles, with the conclusion phrased as an equality of weak
  equivalence classes.
- `kpTensorFactorsFor_of_kp`: the Kazhdan–Patterson cocycles
  `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, twisted by `c`, satisfy
  `KPTensorFactorsFor`, by the Library theorem `kpMetaplecticTensorProductFactors`.
- `isKPWeakCuspidalSupport_of_uniform`: if `π` embeds into the normalized induction along
  `BlockShape.uniform k d hd` of a quasicuspidal metaplectic tensor product
  `ρ = (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` of irreducible `ρᵢ`, then `[ρ₁] + ⋯ + [ρₖ]` is a weak cuspidal
  support of `π`. This is the definition unfolded.
- `IsKPWeakCuspidalSupport.eq_of_uniform`: assume `KPTensorFactorsFor`. Let `π` be
  irreducible and embed into the normalized induction along `BlockShape.uniform k d hd`
  (with `0 < k`) of an irreducible quasicuspidal metaplectic tensor product
  `ρ = (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω`. Then every weak cuspidal support `S` of `π` equals
  `[ρ₁] + ⋯ + [ρₖ]`, i.e.
  `S = Multiset.map (fun i => kpWeakClassOf (ρs i) (hρs i)) Finset.univ.val`.
- `IsKPWeakCuspidalSupport.eq_of_size_eq`: the same conclusion for any block shape `B` of
  `r` with `0 < B.length` all of whose blocks have size `d` (`∀ i, B.size i = d`). In
  particular it applies to the one-block shape of a single representation and to
  concatenations of uniform shapes of the same block size.

## Proof of `IsKPWeakCuspidalSupport.eq_of_uniform`

Let `S` come from a datum `(C, ρ'')`, `ρ'' = (ρ''₁ ⊗ ⋯ ⊗ ρ''ₗ)_{ω''}`, with
`π ↪ i_C(ρ'')`. Write `U = BlockShape.uniform k d hd`.

1. *Association.* `π` is an irreducible subquotient of both `i_U(ρ)` and `i_C(ρ'')`, so the
   equivalence of the third and first conditions in the Library theorem `kpCuspidalSupport`
   (the statement `KPCuspidalSupportStatement`; Proposition 5.6 of the source) makes the two
   data associated (`KPCuspidalDataAssociated`): there are a permutation `w` and a lift `g`
   of its permutation matrix with `g⁻¹ M̃_C g = M̃_U` and `ρ^g ≅ ρ''`.
2. *Same shape.* Projecting to `GL_{kd}(F)`, the permutation matrix of `w` conjugates the
   standard Levi of `U` onto that of `C` (`CuspidalSupport.ConjugatesLevi`). A standard
   Levi conjugate to a uniform one has the same shape (Library
   `Geometric.eq_shape_of_uniform_conjugatesLevi`), so `C = U`.
3. *Block reordering.* Now `g` normalizes the uniform covered Levi. By the Library theorem
   `exists_kpUniformPermutationLift_inv_mul_mem` there is a permutation `e` of the blocks
   with `g⁻¹ t ∈ M̃_U` for the canonical lift `t = kpUniformPermutationLift hd _ e`. Write
   `t = g ℓ` with `ℓ ∈ M̃_U`.
4. *Conjugates.* The conjugate `ρ^t` (`kpGenuineLeviConjugate`) is isomorphic to `ρ''`:
   transport by `t = g ℓ` is transport by `ℓ` followed by transport by `g`
   (`Aubert.General.conjugationFunctorCompIsoApp`), transport by the Levi element `ℓ` is
   isomorphic to the identity through `ρ(ℓ)` (`Aubert.General.conjugationFunctorInnerIso`),
   and `ρ^g ≅ ρ''` by step 1.
5. *Factors.* By the Library theorem `IsGenuineMetaplecticTensorProduct.uniform_permutation`,
   `ρ^t` is a metaplectic tensor product of `(ρ_{e(1)}, …, ρ_{e(k)})` for `ω`; transporting
   along the isomorphism of step 4 (`IsGenuineMetaplecticTensorProduct.of_iso`), so is
   `ρ''`. Since `ρ''` is also a metaplectic tensor product of the `ρ''ᵢ`,
   `KPTensorFactorsFor` gives `[ρ''ᵢ] = [ρ_{e(i)}]` for every `i`.
6. *Multisets.* Hence `S = Σᵢ [ρ_{e(i)}] = Σᵢ [ρᵢ]`, reindexing along the bijection `e`
   (`Multiset.map_univ_val_equiv`).

## Proof of `IsKPWeakCuspidalSupport.eq_of_size_eq`

Since all blocks of `B` have size `d`, `r = B.length * d`. After substituting this value of
`r`, the shape `B` equals `BlockShape.uniform B.length d hd`
(`CuspidalSupport.TotalConjugatingCount.shape_ext`), and the uniform case applies.

## Scope

Only the case of a datum with blocks of equal size is treated. For mixed block sizes the
Library's reduction of Weyl transporters to block reorderings
(`exists_kpUniformPermutationLift_inv_mul_mem`) and the transport of metaplectic tensor
products (`IsGenuineMetaplecticTensorProduct.uniform_permutation`) are stated for uniform
shapes only, and this module does not use the general form of Proposition 4.13 of the
source.
