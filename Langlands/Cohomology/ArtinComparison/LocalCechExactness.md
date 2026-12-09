# Čech cochains of a fixed cover over the preimages of opens of a base

This file develops a small Čech formalism for presheaves of abelian groups on a topological
space `X`, relative to a continuous map `f : X ⟶ B`. It serves to prove surjectivity of direct
images `f_*` without defining higher direct images. Everything here is elementary homological
algebra on sections; no cohomology theory is used.

## Cochains and the differential

Fix a family of opens `U : ι → Opens X` indexed by a linearly ordered type `ι`, and an open `Z`.

- `cechOpen U Z σ` is `U (σ 0) ⊓ ⋯ ⊓ U (σ q) ⊓ Z` for a strictly increasing tuple
  `σ : Fin (q + 1) ↪o ι`.
- `CechCochain P U Z q` is the group of alternating Čech `q`-cochains of `P` over `Z`. These are
  functions assigning to each strictly increasing tuple `σ` a section of `P` over
  `cechOpen U Z σ`. Indexing by order embeddings is the usual ordered (alternating) Čech complex.
  In particular a family of `n + 1` opens has no cochains in degrees above `n`
  (`isEmpty_orderEmbedding_fin`).
- `cechFace σ j` deletes the `j`-th entry of `σ` (through `Fin.succAboveOrderEmb`).
  `cechDiff P U Z q` is the differential `(δ c)(σ) = ∑ⱼ (-1)ʲ c(cechFace σ j)|`, and
  `cechDiff_cechDiff` proves `δ ∘ δ = 0` from the simplicial identity
  `cechFace_cechFace_of_le`.
- `cechRes` restricts cochains from `Z` to a smaller open `Z'`. `cechMap φ` applies a morphism
  of presheaves `φ` to cochains. Both commute with `cechDiff` (`cechRes_cechDiff`,
  `cechMap_cechDiff`). `cechMap` is additive in `φ` (`cechMap_add`, `cechMap_sum`) and
  functorial (`cechMap_comp`, `cechMap_id`).
- `cechAug U Z` is the augmentation, which restricts a section over `Z` to the opens `U i ⊓ Z`.
  When `P` is a sheaf and the `U i` cover `X`, it is injective (`eq_of_cechAug_eq`). Every
  `0`-cocycle is then the augmentation of a section (`exists_cechAug_eq`).

## Local exactness relative to `f`

- `IsLocallyCechExact P f U q` says that the Čech complexes of `P` over the preimages `f⁻¹(V)`
  are exact in degree `q + 1` locally on `B`. Take an open `V` of `B`, a point `b ∈ V` and a
  cocycle `c` of degree `q + 1` over `f⁻¹(V)`. There must be an open `V' ⊆ V` containing `b`
  such that the restriction of `c` to `f⁻¹(V')` is `δ e` for a cochain `e` of degree `q` over
  `f⁻¹(V')`. Throughout, "local exactness with parameter `q`" means this exactness in Čech
  degree `q + 1`; parameter `0` is exactness in Čech degree `1`.
- `CechLiftsLocally β f U q` says the same of lifting along `β : P ⟶ P'`. Every `q`-cochain of
  `P'` over `f⁻¹(V)` becomes, over `f⁻¹(V')` for some open `V'` around a given point, the image
  of a cochain of `P`.
- `interPreimage f W` is the functor `V ↦ W ⊓ f⁻¹(V)` from the opens of `B` to the opens of `X`.
  For `W = U (σ 0) ⊓ ⋯ ⊓ U (σ q)`, the presheaf `V ↦ P(W ⊓ f⁻¹(V))` on `B` is the direct image
  of `P|_W`.

## Results

- `isLocallyCechExact_of_exact` (dévissage). Let `P₁ ⟶ P₂ ⟶ P₃` be exact on sections with
  `P₁ ⟶ P₂` injective on sections. Assume that cochains of degree `m + 1` lift locally along
  `P₂ ⟶ P₃`, that `P₁` is locally exact with parameter `m + 1` (Čech degree `m + 2`) and that
  `P₂` is locally exact with parameter `m` (Čech degree `m + 1`). Then `P₃` is locally exact
  with parameter `m` (Čech degree `m + 1`). The proof is the diagram chase behind
  the long exact sequence `H^{m+1}(P₂) → H^{m+1}(P₃) → H^{m+2}(P₁)`, done on cochains, with the
  open `V'` shrunk at each of the finitely many steps.
- `isLocallyCechExact_of_retract`. Suppose `P` is a retract of a finite family `Q j`, that is,
  there are `p j : P ⟶ Q j` and `i j : Q j ⟶ P` with `∑ⱼ p j ≫ i j = 𝟙 P`. If every `Q j` is
  locally exact, then so is `P`. The finitely many opens `V'` are intersected using
  `exists_opens_le_of_finite`. `isLocallyCechExact_of_iso` is the case of an isomorphism.
- `isLocallyCechExact_of_isEmpty`. When there are no strictly increasing tuples of length
  `q + 2`, so no cochains of Čech degree `q + 1`, every presheaf is locally exact with
  parameter `q`.
- `cechLiftsLocally_of_isLocallySurjective` (`ι` finite). Suppose that, for each tuple `σ`, the
  morphism `β` restricted along `interPreimage f (U (σ 0) ⊓ ⋯ ⊓ U (σ q))` is a locally surjective
  morphism of presheaves on `B`. Then cochains of degree `q` lift locally along `β`.
- `isLocallySurjective_of_isLocallyCechExact` (degree zero). Let `P₁ ⟶ P₂ ⟶ P₃` be as in the
  dévissage, with `P₂` and `P₃` sheaves and with the `U i` covering `X`. Assume that
  `0`-cochains lift locally along `P₂ ⟶ P₃` and that `P₁` is locally exact with parameter `0`,
  that is in Čech degree `1`. Then
  the direct image `f_* P₂ ⟶ f_* P₃`, that is `β` restricted along `Opens.map f`, is locally
  surjective on `B`. A section `s` of `P₃` over `f⁻¹(V)` gives the cocycle `cechAug s`. A local
  lift of it to `P₂` has a coboundary that comes from a cocycle of `P₁` of degree `1`. That
  cocycle is locally a coboundary `δ a`. Correcting the lift by the image of `a` gives a
  `0`-cocycle of `P₂`, which glues to a section by `exists_cechAug_eq`. Its image agrees with
  `s` by `eq_of_cechAug_eq`.

## Mathematical origin

The ordered alternating Čech complex and the connecting map chase are standard; see Serre,
*Géométrie algébrique et géométrie analytique* (Ann. Inst. Fourier 6, 1956), n° 13, where the
same descending induction on the degree is run with cohomology groups. In this file the groups
are replaced by local exactness over the opens of the base, as Grothendieck does in SGA 1,
Exposé XII, proof of Théorème 4.2, case 1), by passing from cohomology groups to cohomology
sheaves.
