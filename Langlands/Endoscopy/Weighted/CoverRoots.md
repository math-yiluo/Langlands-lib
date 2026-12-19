# The roots and the split centre of the simply connected cover of a Levi subgroup

Module `Langlands.Endoscopy.Weighted.CoverRoots`.

This module states two group-theoretic facts about the preimages of Levi subgroups in the simply
connected cover of the derived group. They are the inputs of the passage to the simply connected
cover in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.4, pp. 144–147 (the statement `SimplyConnectedPassageStatement` of
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi`). The module states them and does not prove
them.

## Setting

As in `Langlands.Endoscopy.Weighted.SimplyConnectedLevi`:

* `D` is the connected centralizer (`P.D`), `A₀` a split torus of `D` with root realization
  `Rr : RootRealization i₀ R` in the Euclidean space `E`, and `V : LeviTorus …` the split central
  torus `A_R` of the Levi subgroup `R = L.R`, with `𝔞_R = Rr.subtorusSpace V.f`.
* `FLv : FaceLevi Rr V Q` is the Levi subgroup `L_Q`, the centralizer in `D` of the cocharacter
  `ν_Q = FLv.ν` of `A_R`, whose vector cuts out the face `Q`.
* `CL : CoverLevi FLv` gives the simply connected cover `D_sc → D_der → D` and the preimages
  `L_sc = CL.levi ⊇ R_sc = CL.small`.
* `CA : CoverArrangement CL` gives a split torus `A₀s` of `L_sc` (`CA.i₀s`), the split central
  torus `A_{R_sc}` of `R_sc` (`CA.Vs.torus`, mapping to `A₀s` by `CA.Vs.f`), and the map
  `τ = CA.τ : A_{R_sc} → A_R` compatible with `R_sc → R`.

Characters and cocharacters are morphisms of commutative group schemes (`characterLattice`,
`cocharacterLattice`), so `CA.τ ≫ V.f ≫ χ` is the restriction of a character `χ` of `A₀` to
`A_{R_sc}` through `τ`, and `latticePairing A₀ χ (FLv.ν ≫ V.f)` is `⟨χ, ν_Q⟩`.

## `CoverRestrictedRootStatement`

For every nonzero character `ψ` of `A_{R_sc}`:

`(∃ χ ∈ relativeRoots i₀, ⟨χ, ν_Q⟩ = 0 ∧ χ ∘ V.f ∘ τ = ψ) ↔ ∃ χs ∈ relativeRoots CA.i₀s, χs ∘ CA.Vs.f = ψ`.

Here `relativeRoots` is the set of nonzero weights of a split torus on the Lie algebra
(`Langlands.GroupScheme.relativeRoots`).

*Why it holds.* The Lie algebra of the centralizer `L_Q` of `ν_Q` is the sum of the weight spaces
of `A₀` on `Lie(D)` whose weights vanish on `ν_Q`, and the weights of `A_{R_sc}` acting through
`τ` are the restrictions of these weights; so the left side says that `ψ` is a nonzero weight of
`A_{R_sc}` on `Lie(L_Q)`. Likewise the right side says that `ψ` is a nonzero weight of `A_{R_sc}`
on `Lie(L_sc)` (the weights of `A_{R_sc}` are the restrictions of those of any split torus
containing its image, and the zero weight restricts to zero). The map `L_sc → L_Q` is a central
isogeny onto the derived group of `L_Q` and is equivariant for `A_{R_sc}` (by `CA.compat`,
`CL.commR` and `LeviTorus.inLevi`); it identifies the root spaces, and the centre of `L_Q`
contributes only the weight `0`. So both sides describe the same set of nonzero weights.

## `CoverSubtorusSpaceStatement`

For an actual arrangement `A : CentralizerArrangement L` (with `Rr = A.Rr`, `V = A.V`):

`𝔞_R ⊓ (centralSpace A.R)ᗮ ≤ A.Rr.subtorusSpace (CA.τ ≫ A.V.f)`,

that is, every vector of `𝔞_R` orthogonal to `𝔞_D` (the common kernel of the roots, which
contains the orthogonal complement of the realized cocharacter space because of the auxiliary
roots `pad`) is a real combination of the vectors of the cocharacters `ν ≫ τ` of `A_R` coming
from `A_{R_sc}`.

*Why it holds.* Inside the realized cocharacter space, `(centralSpace A.R)ᗮ` is the span of the
realized roots. The arrangement realizes the reflection in each root by an element of the
normalizer of `A₀` (`A.reflections`); since the cocharacter `ν - n·ν` is killed by every
character of `D`, the coroot directions lie in the cocharacters of `A₀ ∩ D_der`, and the
reflection formula makes each coroot vector proportional to its root. Hence
`𝔞_R ∩ 𝔞_Dᗮ ⊆ 𝔞_R ∩ X_*(A₀ ∩ D_der) ⊗ ℝ = X_*((A_R ∩ D_der)°) ⊗ ℝ`. The identity component of
the preimage of `(A_R ∩ D_der)°` in `D_sc` is a split torus central in `R_sc`, so (by the fields
`centralizer`, `injective` and `finiteIndex` of the `LeviTorus` `CA.Vs`) it is contained, up to
isogeny, in the image of `A_{R_sc}`; mapping back by `τ` gives the inclusion. This is the point
where Waldspurger uses the invariance of the form under the Weyl group (§2.1, p. 120): without it
`𝔞_D` need not be orthogonal to the derived directions.

## Use

The comparison of the weights `v^{L_Q}_R` and `v^{L_sc}_{R_sc}` in §4.4 matches the chambers and
the simple roots of `leviRoots A.R Q` on `𝔞_R` with those of the roots of `L_sc` on `𝔞_{R_sc}`
through the isometry `𝔞_{R_sc} → 𝔞_R` defined by `τ`. The first statement matches the restricted
roots through the pairing with cocharacters of `A_{R_sc}`; the second shows that the restricted
roots of `leviRoots A.R Q`, which lie in `𝔞_R ∩ 𝔞_Dᗮ`, lie in the image of that isometry.
