# Proof of the uniqueness of the local constituents of a closed irreducible summand of `L²`

Module `Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentProof`, namespace
`Langlands.Shimura.HarrisClozel`.

## Result

`closedIrreducibleFiniteConstituentUniqueness F G` proves
`ClosedIrreducibleFiniteConstituentUniquenessStatement F G` (module
`Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement`) for every number field
`F` and every group scheme `G` over `Spec F` whose underlying scheme is affine and locally of
finite type. That is: for every proof `hCST` of `CentralSplitTorusCharacterStatement`, every
proof `hG` that `G` is connected reductive, every closed irreducible subrepresentation `T`
(`IsClosedIrreducible T`) of the right translation action
`canonicalL2RightAction F G hCST hG` of `G(𝔸_F)` on `L²([G])`, every finite place `v` of `F` and
every two finite constituents `τ` on `X` and `τ'` on `X'` of `T` at `v`
(`IsFiniteConstituent`), there is an isomorphism of representations `τ ≅ τ'`. The theorem has
no hypotheses beyond those of the statement.

## Proof

The proof applies the Library's isotypy theorem for irreducible summands of `L²([G])`,
`Langlands.TraceFormula.L2Factorization.finite_factor_isotypic` (module
`Langlands.TraceFormula.L2Factorization.FiniteClauses`). Its standing hypotheses are a closed
subspace `P` of `L²([G])` that is an irreducible subrepresentation
(`Langlands.Analysis.IsIrreducibleSubrepresentation`) of
`canonicalL2RightAction F G centralSplitTorusCharacter hG`, and the total disconnectedness of
`G(F_w)` at every finite place `w`. The steps are:

1. `IsFiniteConstituent T.toRepresentation v X τ` unpacks into: `τ` is irreducible, `τ` is
   admissible, and there is an injective linear map `f : X → T` with
   `f (τ y x) = T.toRepresentation (ofPlace y) (f x)` for `y ∈ G(F_v)`, where `ofPlace` is
   `AdelicGroupPoints.ofPlace F G (.inr v)`. The same holds for `τ'`, with `f'`.
2. `G(F_w)` is totally disconnected at every finite place `w`
   (`Langlands.Global.placeGroupPoints_totallyDisconnectedSpace`, module
   `Langlands.GroupScheme.AffinePointTotallyDisconnected`); this is introduced as a local
   instance.
3. Let `P` be the underlying closed subspace of `T`. Since `hCST` is a proof of a proposition,
   `canonicalL2RightAction F G hCST hG` is the action
   `canonicalL2RightAction F G centralSplitTorusCharacter hG` used by `finite_factor_isotypic`.
   `IsClosedIrreducible T` gives that `P` is an irreducible subrepresentation of it
   (`IsClosedIrreducible.isIrreducibleSubrepresentation`, module
   `Langlands.Shimura.Unitary.GeneralLinearDiscreteCuspidalSupportComparison`), and `P` is
   complete because it is closed.
4. `X` and `X'` are nontrivial: an irreducible representation is a simple module over the group
   algebra (`Representation.irreducible_iff_isSimpleModule_asModule`), and a simple module is
   nontrivial. Hence the injective maps `f` and `f'` are nonzero (`LinearMap.ne_zero_of_injective`).
5. With `j = f : X → P` and `j' : X' → L²([G])` the composite of `f'` with the inclusion of `P`,
   the intertwining properties of `f` and `f'` are the equivariance hypotheses of
   `finite_factor_isotypic` for the restriction of the right regular action to `P` and for the
   action `αq` of `G(F_v)` on `L²([G])`, and the range of `j'` lies in `P`. `τ'` is smooth
   because it is admissible.
6. `finite_factor_isotypic`, applied to the admissible irreducible `τ` with `j` and to the smooth
   irreducible `τ'` with `j'`, gives a linear isomorphism `e : X' ≃ X` with
   `e (τ' y x) = τ y (e x)`. Its inverse `e⁻¹` satisfies `e⁻¹ (τ y x) = τ' y (e⁻¹ x)` and is the
   required equivalence `τ ≅ τ'` (`Representation.Equiv.mk`).

The isotypy theorem itself is `Langlands.TraceFormula.IsotypicTrace.isotypic_of_occurrence`,
applied with the group `G(𝔸_F)`, the inclusion of `G(F_v)` and a Haar measure on `G(F_v)`; every
element of `G(𝔸_F)` is a point of `G(F_v)` times an element commuting with `G(F_v)`
(`IsotypicTrace.exists_split`). It writes `P` as the Hilbert sum of the closures of the images
of injective `G(F_v)`-equivariant maps from `τ`, uses that `j'` has a nonzero orthogonal
projection to one of these summands, factors that projection through `τ` (its values are
smooth vectors), and concludes by irreducibility of both representations. This is a unitary,
abstract form of the isotypy at the end of the proof of Flath's Theorem 1 ("the restriction of
`W` to `G_i` is `W_i`-isotypic"; D. Flath, *Decomposition of representations into tensor
products*, Proc. Sympos. Pure Math. 33 (1979), Part 1, printed pp. 179–180), where `G_i` is a
direct factor of a product group. It uses neither a Hilbert tensor product factorization of `T` nor the theorem that reductive
`p`-adic groups are of type I.

The route differs from the Hecke algebra argument outlined in the statement's Markdown: the
proof uses no Hecke algebra of a compact open subgroup and no comparison of simple Hecke modules
with smooth representations, since the Library's isotypy theorem already identifies every
irreducible smooth representation of `G(F_v)` embedding into `T` with one admissible one.
