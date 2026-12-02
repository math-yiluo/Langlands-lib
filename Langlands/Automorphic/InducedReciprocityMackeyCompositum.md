# Mackey constituents of a reciprocity induction through a compositum

Module `Langlands.Automorphic.InducedReciprocityMackeyCompositum`, namespace
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup`.

Let `F ⊆ E, D ⊆ L` be number fields with `L/F` and `E/F` Galois. For an intermediate
field `X` of `L/F`, `W_{L/X}` is `RelativeWeilGroup c X L` for a class family `c` with
`h : FundamentalClass.Restriction c`, `T_X : W_{L/X} → C_X` is the Library's
`transfer c X L` and `τ_X (w) = T_X (w)⁻¹`. For a Hecke character `ξ` of `D`, the module
`HenniartMonomialMackey` decomposes the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` into the Mackey constituents
`mackeyReciprocityConstituent c F E D L h ξ g`, one for each representative `g` of a double
coset. The module `InducedReciprocityMackeyConjugate` identifies the constituent at `g` with a
reciprocity induction over `E` when the image of `E` in `L` lies in the image of `D`. For a general step this
module passes to a field `D₁` of `L/F` containing `D` whose fixing
group in `Gal(L/F)` is the intersection of the fixing groups of `D` and `E`, that is, the
compositum `E · D`, and the norm pullback `ξ ∘ N_{D₁/D}` of the character.

The hypotheses characterize the compositum. The instance `IsScalarTower D D₁ L`
places `D` in `D₁`. The hypothesis `hED₁` places the image of `E` in the image of `D₁`,
and `hD₁` says that an element of `Gal(L/F)` fixing `D` and `E` pointwise fixes `D₁`.

## Results

- `nonempty_induce_equiv_of_eq`: induction from two equal subgroups of finite index of
  representations that agree on the common subgroup gives equivalent representations.
- `transfer_eq_ideleClassNorm_of_restrictionInclusion_eq`: if `D ⊆ D₁ ⊆ L`, and
  `z ∈ W_{L/D}` and `y ∈ W_{L/D₁}` have the same image in `W_{L/F}`, then
  `T_D z = N_{D₁/D} (T_{D₁} y)`.
- `rangeReciprocityCharacter_eq_of_mem_range`: on the common image of `W_{L/D}` and
  `W_{L/D₁}` in `W_{L/F}`, the reciprocity character `ξ ∘ τ_D` (in the Library's form
  `rangeReciprocityCharacter`, read on the image of `W_{L/D}`) equals the reciprocity
  character of `ξ ∘ N_{D₁/D}` of `D₁`.
- `mem_range_restrictionInclusion_compositum_iff`: under `hED₁` and `hD₁`, the image of
  `W_{L/D₁}` in `W_{L/F}` is the intersection of the images of `W_{L/D}` and `W_{L/E}`.
- `conj_mem_range_restrictionInclusion`: for `E/F` normal, the image of `W_{L/E}` in
  `W_{L/F}` is a normal subgroup.
- `nonempty_mackeyReciprocityConstituent_equiv_compositum`: under `hED₁` and `hD₁`, for every
  `g ∈ W_{L/F}`, the Mackey constituent at `g` of the restriction of
  `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` is equivalent to the Mackey constituent at `g` of the
  restriction of `Ind_{W_{L/D₁}}^{W_{L/F}} ((ξ ∘ N_{D₁/D}) ∘ τ_{D₁})`.
- `exists_mackeyReciprocityConstituent_equiv_of_compositum`: under `hED₁` and `hD₁`, for
  every `g ∈ W_{L/F}` with image `σ` in `Gal(L/F)`, there are an intermediate field `M` of
  `L/E` and a ring isomorphism `f : M ≃+* D₁` with `σ (a) = f (a)` in `L`, such that the
  Mackey constituent at `g` of the restriction of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` is
  equivalent to `inducedReciprocityRepresentation c E M L h (HeckeCharacter.comap f (ξ ∘ N_{D₁/D}))`.

## Proofs

*Transfer and norm.* The Library has the compatibility of transfer with the norm for one
inclusion (`transferNormCompatibility`, module `RelativeWeilTransferNormProof`), but no
transitivity of the inclusions `restrictionInclusion`. The proof compares the two embeddings
of `W_{L/D₁}` into `W_{L/F}`: directly, and through `W_{L/D}`. Both have images characterized
by the elements fixing `D₁` (`range_restrictionInclusion`), so they differ by an automorphism
`φ` of `W_{L/D₁}`; it is built with `InductionAlong.rangeInverse` and is bijective. On the
image of `C_L` it is the identity, so `transfer_map_of_bijective` (module
`RelativeWeilTransferConjugation`) with the identity isomorphisms gives
`T_{D₁} (φ y) = T_{D₁} y`. Then `T_D z = T_D (incl (φ y)) = N_{D₁/D} (T_{D₁} (φ y))` by
`transferNormCompatibility`, which is the claim.

*The character.* By `reciprocityCharacter_apply` both characters are inverses of a Hecke
character evaluated at a transfer. The transfer comparison above identifies the two characters.

*The subgroups.* Images of `W_{L/X}` in `W_{L/F}` are inverse images of the fixing groups
in `Gal(L/F)` (`range_restrictionInclusion`, `mem_range_restrictScalarsHom_iff`). The
intersection claim is then the hypothesis `hD₁` in one direction and `IsScalarTower D D₁ L`
with `hED₁` in the other. Normality uses `AlgEquiv.restrictNormal_commutes`.

*The Mackey constituents.* Write `H`, `H₁`, `K` for the images of `W_{L/D}`, `W_{L/D₁}`,
`W_{L/E}` in `W_{L/F}`. The constituent at `g` is induced from `g⁻¹ H g ∩ K` (read in `K`).
For `k ∈ K`, `g k g⁻¹ ∈ K` by normality, so `g k g⁻¹ ∈ H` exactly when `g k g⁻¹ ∈ H₁`, and
`g⁻¹ H g ∩ K = g⁻¹ H₁ g ∩ K`. On this subgroup the two conjugated characters agree by the
character comparison, and `nonempty_induce_equiv_of_eq` with `restrictEquiv` gives the
equivalence of the two constituents. Since `E ⊆ D₁` (hypothesis `hED₁`), the module
`InducedReciprocityMackeyConjugate` identifies the second constituent
(`exists_mackeyReciprocityConstituent_equiv` for `D₁` and `ξ ∘ N_{D₁/D}`), and composing the
two equivalences gives the last result.

## Source

The decomposition of the restriction of an induced representation is Mackey's formula
(J.-P. Serre, *Linear representations of finite groups*, 1977, §7.3, Proposition 22). The
compatibility of the norm with the inclusion of Weil groups is J. Tate, *Number theoretic
background*, Proc. Sympos. Pure Math. 33 (1979), part 2, (1.2.2), p. 4. The constituents are
the Weil-group form of the Mackey constituents `I(a, i, ξ)` in the proof of Proposition 4.8 of
M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), pp. 201–203, at a step field `E` inside the tower.
The argument through the compositum treats general step fields.
