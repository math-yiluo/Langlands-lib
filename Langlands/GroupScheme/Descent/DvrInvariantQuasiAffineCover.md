# A fibre-dense invariant open covered by invariant quasi-affine opens

Module `Langlands.GroupScheme.Descent.DvrInvariantQuasiAffineCover`. Let `R → R'` be a faithfully
flat extension of discrete valuation rings, `G` a smooth, separated, quasi-compact group scheme
locally of finite type over `R'`, and `D : Datum (Spec.algebraMap R R') G` an actual Čech
descent datum. The main theorem produces an invariant open that is dense in every fibre and
has a cartesian quotient.

## Auxiliary statements

- `eq_of_specializes_of_mem_fibreGenericPoints`: a point of the Library's
  `fibreGenericPoints p` (images of generic points of components of fibres) has no proper
  generization in its fibre. This is the Library's
  `SmoothDvrFibreGenericPoints.noProperGenerization_in_fibre`.
- `not_mem_closure_of_mem_fibreGenericPoints`: in a noetherian scheme, let `η` be a fibre
  generic point outside an open `W`, and let `T ⊆ W` be a set whose closure lies in the fibre
  of `η`. Then `η` is not in the closure of `T`. The proof writes `closure T` as a finite union
  of irreducible closed sets (`NoetherianSpace.exists_finite_set_isClosed_irreducible`) and keeps
  those that meet `T`; their union is closed and contains `T`. If `η` lay in one of them, its
  generic point would lie in `W`, since it generizes a point of `T` and `W` is open. It would
  also lie in the fibre of `η` and generize `η`, so it would equal `η`, a contradiction.
- `specAlgebraMap_eq_closedPoint_iff`: for a faithfully flat extension of DVRs, the map of
  spectra sends exactly the closed point to the closed point. `Spec R' ⟶ Spec R` is injective
  (`injective_of_surjective_dvrSpec`), and the closed point maps to the closed point because a
  faithfully flat map of local rings is local (`IsLocalRing.comap_closedPoint`).

## Main theorem

`Datum.exists_fibreDense_invariantOpenQuotient`: let `X₁` be an invariant open whose generic
part `X₁ ⊓ G.X.hom ⁻¹ᵁ genericOpen R'` is affine and which contains all fibre generic points of
`G.X.hom`. Then there is an open `W` with `FibreGenerizationDense G.X.hom W` and an
`InvariantOpenQuotient D W`.

Proof. Let `W` be the supremum of all invariant quasi-affine opens of `G`. It is invariant,
since each member is. Every point of `W` lies in an invariant quasi-affine open contained in
`W`, so the Library's `Datum.InvariantQuasiAffineOpens.invariantOpenQuotient` (fpqc gluing of
quasi-affine quotients, BLR §6.1, Theorem 6(b)) gives the quotient. By the Library's
`fibreGenericPoints_subset_iff`, fibre density amounts to `W` containing every fibre generic
point `η`.

- If `η` lies over the generic point, then `η ∈ X₁`. The one-step theorem
  `Datum.exists_invariant_quasiAffine_of_genericAffine` (module
  `DvrAffinizationUnramifiedLocus`) applied to `X₁` gives an invariant quasi-affine open
  containing the generic part of `X₁`, so `η ∈ W`.
- If `η` lies over the closed point and is not in `W`, consider the ideal
  `I = vanishingIdeal {closed point of Spec R}` pulled back along `W ⟶ Spec R`. It is invariant
  on `W`, because the two composites from the relation scheme to `Spec R` agree
  (`Datum.relation_base`). The Library's `Datum.ideal_map_open_invariant` makes its schematic
  closure in `G` invariant. The support `Z` of that closure is the closure of the special fibre
  of `W` (`Scheme.IdealSheafData.support_map`, `support_comap`), so `Z` lies in the special
  fibre and does not contain `η` by the auxiliary statement above. The invariant open
  `X'' = X₁ ∖ Z` has the same affine generic part as `X₁` and contains `η`. The one-step
  theorem gives an invariant quasi-affine open `N ≤ X''` meeting the special fibre at some `z`.
  But `N ≤ W`, so `z` lies in the special fibre of `W`, hence in `Z`, contradicting `z ∈ X''`.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, last paragraph of the
proof of Theorem 1, printed p. 162 (PDF p. 169), literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. The source removes the
special components meeting the open already found and repeats, using the finitely many
components of the special fibre. This module argues by contradiction with the union of all
invariant quasi-affine opens instead, which avoids the induction on components.
