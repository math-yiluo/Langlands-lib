# Stable blocks and small inducing data for σ-stable standard modules

The module `Langlands.BaseChange.TwistedCharacter.StableStandardInduction` proves two results
in the namespace `Langlands.BaseChange`. Both have the same setting. `F : Type u` is a field
with a topology (`[Field F] [TopologicalSpace F]`; continuity of the field operations of `F` is
not assumed). `E : PadicField.{v} p` is a field presented as a `PadicField` with p-adic
topological data `T` and an `F`-algebra structure on its carrier. The topology `T.topology` on
`E` is the `F`-module topology (`hModule : IsModuleTopology F E.Carrier` for `T.topology`).
Finally `σ : E ≃ₐ[F] E`.

## `isSigmaStable_blocks_of_langlandsHead`

Let `0 < n` and let `z` be an arbitrary universe. Let `d : T.TemperedLanglandsDatum.{max v z} n`
be a tempered Langlands datum whose blocks have carriers in `Type (max v z)`. Let `π` be a smooth
representation of `GL_n(E)` on a space in `Type (max v z)`
(`SmoothRep.{0,v,max v z}`) that is an irreducible Langlands head of `d`
(`d.IsLanglandsHead π`). If `π` is σ-stable (`IsSigmaStable σ n π.representation`), then every
tempered block `d.blocks i` is σ-stable (`IsSigmaStable σ (d.shape.size i)`).

Proof. `entrywisePullbackLanglandsDatum` (module
`Langlands.BaseChange.TwistedCharacter.StableLanglandsData`) pulls `d` back along the entrywise
action of `σ`, with the same block shape and exponents, and
`entrywisePullbackStandardModuleEquiv` identifies its standard module with the pullback of the
standard module of `d`. Transporting the head relation along this identification makes the
pullback `π^σ` an irreducible Langlands quotient of the pulled-back datum. The σ-stability of
`π` gives an isomorphism `π ≅ π^σ`, so ordered Langlands-data uniqueness
(`glRegularLanglandsDataUniqueness`) gives an order isomorphism of the finite block index with
itself and an isomorphism of the matching blocks. An order automorphism of `Fin k` is the
identity, so each block `d.blocks i` is isomorphic to its own entrywise pullback.

## `exists_small_stable_levi_of_normalizedProductEquiv`

Let `B` be a block shape of `n`, and let `ρ i` be smooth σ-stable representations of the block
groups `GL_{nᵢ}(E)` on spaces `V i : Type z`, for an arbitrary universe `z`. Let `τ` be an
irreducible admissible representation of `GL_n(E)` on a space `W : Type w`, for an independent
universe `w`, that is isomorphic to their normalized product `T.normalizedProductInduced B ρ`. Then there are a space `X : Type w` and a smooth
representation `Ξ` of the Levi product `B.Levi E` on `X` with `IsLeviSigmaStable σ B Ξ` such that
`τ` is isomorphic to `Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))`.

Proof. The normalized product is the unnormalized smooth induction of the external tensor
product `B.blockTensor ρ` twisted by the half modulus `T.leviHalfModulus B`. The modulus is
invariant under the entrywise action of `σ` on the Levi (`leviModulus_leviAut`), so the tensor
product of the block intertwiners (`leviTensorIntertwiner`) twisted by the half modulus is an
isomorphism of the twisted tensor product onto its σ-conjugate. The twisted tensor product is
smooth, because the kernel of the half modulus is open. Since `τ` is irreducible and admissible,
so is the inducing representation (`BlockShape.isIrreducible_isAdmissible_of_smoothInduced`).
The Levi product is separable, so `exists_irreducible_smoothRep_equiv_of_separable` gives an
isomorphic smooth realization of the inducing representation on a space in `Type w`, the
universe of `W`. The σ-intertwiner is transported to this realization, and functoriality of
smooth induction (`Induction.smoothInducedEquiv`) gives the isomorphism of `τ` with the
induction of the realization.

## Sources

The block comparison carries out the use of the uniqueness of the Langlands classification in
G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), II.5.8 (printed p. 106: "Puisque Π est
σ-stable, Ξ′ l'est aussi"), and in J. Arthur, L. Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula* (1989), Chapter 1, proof of Lemma 2.11 (printed p. 19:
"By the uniqueness of the Langlands classification, this implies that Π_M is σ-stable"). The
Levi intertwiner is the tensor construction `B = A₁ ⊗ ⋯ ⊗ A_m` of Henniart–Lemaire II.4.4
(printed p. 85). The change of carrier
universe is a Library construction with no counterpart in the sources: an irreducible smooth
representation of a separable group is spanned by the countable orbit of a nonzero vector.
