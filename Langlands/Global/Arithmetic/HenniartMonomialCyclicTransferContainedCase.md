# Monomial cyclic transfer when the cyclic field is inside the inducing field

Module `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferContainedCase`.

Throughout, `F ⊆ E, D ⊆ L` are number fields in `Type` with `E/F` and `L/F` Galois, `c` is a
class family with restriction law `h`, and `W_{L/E}`, `W_{L/D}` are viewed in `W_{L/F}`
through `restrictionInclusion`. The hypothesis `hED` says that the image of `E` in `L` lies
in the image of `D`. For an intermediate field `X` of `L/F`, `τ_X : W_{L/X} → C_X` is the
pointwise inverse of the transfer `transfer c X L`, so that for a Hecke character `ξ` of `X`
the character `ξ ∘ τ_X` is the Library's `reciprocityCharacter c X L ξ`. For a ring
isomorphism `f`, `f_* = ideleClassEquiv f` is the induced isomorphism of idele-class groups.

## Results

- `Langlands.Global.exists_weakInduction_of_algHom`: assume
  `Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP}`. Let `F` and `D` be
  CM, `AdeleQuotient F` and `AdeleQuotient E` compact, `[E : F]` prime, `ψ : E →ₐ[F] D`, and
  let the Hecke character `ξ` of `D` carry the spaced exact-stabilizer datum
  `IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ` for `F ⊆ D ⊆ Lg`, with
  `NormalizedReciprocity K e`. Then some cuspidal class `c₀` over `E` is a weak automorphic
  induction of `ξ` from `D` to `E`, for the algebra structure `ψ.toAlgebra` of `D` over `E`.
- `RelativeWeilGroup.exists_algHom_of_forall_mem_range`: under `hED` there is
  `ψ : E →ₐ[F] D` with `ψ (x) = x` in `L` for every `x : E`.
- `RelativeWeilGroup.monomialCyclicTransfer_of_forall_mem_range`: assume the hypothesis on
  Proposition 4.8 above and that `c` is arithmetic. Let `F` and `D` be CM, `AdeleQuotient F`
  and `AdeleQuotient E` compact, and `[E : F]` prime. Let `ξ` be a relatively regular
  conjugate-inverse Hecke character of `D` with the spaced exact-stabilizer datum for
  `F ⊆ D ⊆ Lg`, and `π` a cuspidal class over `F` that is a weak automorphic induction of
  `ξ`. If `hED` holds, then the conclusion of
  `HenniartMonomialCyclicTransferExactStabilizerStatement` holds for these data.

## Proof of the weak induction of `ξ` from `D` to `E`

The datum defines a problem `Q` of Proposition 4.8 with base `F`, inducing field `D`, normal
closure `Lg` and character `ξ`, which satisfies the one-place exact-stabilizer hypotheses at
the parity `[D : F] − 1` and the spacing conditions. Let `D₀` be the image of `E` in `Lg`
under `E → D → Lg`; it has prime degree over `F` and lies in the image of `D`, which is the
conjugate field of `Q` at the identity. `exists_auxiliaryMackeyChild_weakInduction` (module
`HarrisProposition48ExactStabilizerMackeyChild`) gives an auxiliary Mackey child `R` of `Q`
at `D₀` and the identity, and a cuspidal class over `R.E` that is a weak automorphic
induction of `R.ξ`. The child datum identifies `R.E` with `D₀`, hence with `E`, and `R.E'`
with the Mackey field of `D₀` at the identity, which `identityMackeyEquiv` (module
`HarrisProposition48IdentityMackey`) identifies with `D`. These isomorphisms commute with
the algebra maps, and `R.ξ` corresponds to `ξ` (`identityMackeyEquiv_comap`). Pulling the
solution back along them (`IsWeakAutomorphicInductionOf.arithmeticComap`) gives `c₀`, a
cuspidal class over `E` that is a weak automorphic induction of `ξ` from `D` to `E`.

## Proof of the transfer

1. `exists_mackey_reciprocity_decomposition` (module `HenniartMonomialMackey`) writes the
   restriction to `W_{L/E}` of `I = Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` as the direct sum of
   irreducible unitary Mackey constituents `A i`, one for each representative `x i` of the
   double cosets `W_{L/D} \ W_{L/F} / W_{L/E}`. A conjugate-inverse character is unitary.
2. Let `σ_i ∈ Gal(L/F)` be the image of `x i`. By
   `exists_mackeyReciprocityConstituent_equiv` (module `InducedReciprocityMackeyConjugate`),
   `A i` is equivalent to `Ind_{W_{L/M_i}}^{W_{L/E}} ((ξ ∘ (f_i)_*) ∘ τ_{M_i})` for a field
   `M_i` between `E` and `L` and an isomorphism `f_i : M_i ≃ D` induced by `σ_i`; here
   `ξ ∘ (f_i)_*` is `HeckeCharacter.comap (f_i) ξ`.
3. Let `c₀` be the cuspidal class over `E` of the first result, a weak automorphic induction
   of `ξ` from `D` to `E`, for `ψ` from `exists_algHom_of_forall_mem_range`. Let `ρ_i` be the
   restriction of `σ_i` to `E`. Then `f_i` and `ρ_i` commute with the algebra maps `E → M_i`
   and `E → D`, so the arithmetic pullback `πE i` of `c₀` along `ρ_i` is a weak automorphic
   induction of `ξ ∘ (f_i)_*` from `M_i` to `E`. The Library theorem
   `weakInductionAssociation` makes `A i` weakly associated with `πE i`.
4. Each `πE i` is unitarizable: by
   `hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf` (module
   `WeakAutomorphicInductionUnitaryCentralCharacter`) a representative has unitary central
   character, since `ξ ∘ (f_i)_*` is unitary, and `isUnitarizable_of_hasUnitaryCentralCharacter`
   applies.
5. There is at least one double coset. By `isWeaklyAssociatedIsobaric_directSum` (module
   `RelativeWeilDirectSumAssociation`) the direct sum of the `A i`, hence the restriction of
   `I`, is weakly associated with the isobaric data of the `πE i`. The representation `I` is
   weakly associated with `π` (`weakInductionAssociation`).
   `IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict` (module
   `RelativeWeilBaseChangeAssociation`, with `localRelativeWeilMapTower`) then makes the
   isobaric data of the `πE i` a weak base change of `π`.

## Source

The case is the restriction step in the proof of M. Harris, *The local Langlands conjecture
for `GL(n)` over a `p`-adic field, `n < p`*, Invent. Math. 134 (1998), Proposition 4.8,
pp. 201–202: the restriction of the monomial induction to a prime cyclic step is the sum of
Mackey constituents, and Harris attaches to each a cuspidal representation weakly
associated with it, using the induction hypothesis for a conjugate of the inducing
character. The weak base change of `π` is not taken from Arthur–Clozel's Theorem 4.2 here.
It follows because `π` is weakly associated with `I` and the isobaric sum with the
restriction of `I` to `W_{L/E}`: by the residue-degree prescription for weak base change
(J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter III, Definition 1.1), the Euler polynomials of the
restriction at unramified places determine the Satake parameters. The weak association is that of G. Henniart, *Une preuve simple des conjectures
de Langlands pour `GL(n)` sur un corps `p`-adique*, Invent. Math. 139 (2000), §2.2. The
module takes the one-place spaced form of Proposition 4.8 as a hypothesis.
