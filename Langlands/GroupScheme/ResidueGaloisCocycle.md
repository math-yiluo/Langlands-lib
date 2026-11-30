# Galois cocycles modulo an ideal of a finite local cover

`Langlands/GroupScheme/ResidueGaloisCocycle.lean`, namespace `Langlands.GroupScheme.ResidueCocycle`.

This module collects the facts about points of a smooth affine group scheme `H` over a ring
`R` with values in an `R`-algebra `B` that a filtration argument on `H(B)` needs:

- Lang's theorem for Galois cocycles with values in residue-field points;
- lifting of points along an adically complete surjection (Hensel's lemma for smooth
  schemes);
- the graded coboundary lemma: a family that is a cocycle modulo the maximal ideal of `B`
  agrees modulo that ideal with a coboundary;
- completeness of the congruence filtration of `H(B)` for an adically complete `B`;
- finiteness of `H(κ)` for a finite ring `κ`.

These are the inputs, for points with values in the integers of a finite unramified extension
of a local field, of the graded step and the completeness step in the proof of Corollary
B.10.14 of Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, as repaired in the
corrections of 1 November 2024 (Lang's theorem on the special fibre of a smooth connected
model, and successive approximation). Points are `H.affinePoints (CommAlgCat.of R B)`, with
coefficient maps `H.affinePointMap`. The Galois action on points of a cover is the published
`GaloisRingCover.conjugate`, and crossed homomorphisms are `GaloisRingCover.IsCrossed`
(module `Langlands.GroupScheme.IntegralGaloisCocycle`).

## Lang's theorem for Galois cocycles

- `exists_coboundary_finiteField`. Let `k` be a finite field, `H` a smooth affine group scheme
  over `Spec k` with connected total space, and `κ` a finite field extension of `k`. Let a
  finite group `Γ` act faithfully on `κ` by `k`-algebra automorphisms (`ρ` injective), with
  `|Γ| = [κ : k]`. Then every crossed homomorphism `Γ → H(κ)` is a coboundary
  `g ↦ f · (ρ g)(f)⁻¹`. The proof follows the published proof of
  `integralGaloisCocycleVanishing`: `GaloisRingCover.tensorHom_bijective` decomposes
  `κ ⊗_k κ` as `∏_Γ κ`, and `GaloisRingCover.exists_coboundary_of_isTrivial` reduces the claim
  to the triviality of a cocycle of `H` on the faithfully flat cover `Spec κ → Spec k`. Here
  that triviality is the published Lang theorem `finiteFieldCocycleVanishing`, in place of
  `integralCocycleVanishing`. Faithfulness on the residue field of `κ` holds because the
  residue map of a field is injective.
- `residueAlgEquiv`, `residueAlgEquivHom`. For a local ring `R` and an algebra `κ` over the
  residue field of `R`, an `R`-algebra automorphism of `κ` is linear over the residue field,
  because `R` maps onto it.
- `exists_coboundary_residue`. Let `R` be a local ring with finite residue field `k` and `H` a
  smooth affine group scheme over `R` with connected special fibre (the total space of the
  base change of `H` along `Spec k → Spec R`). The same conclusion holds for crossed
  homomorphisms `Γ → H(κ)`, where `H(κ)` means the points of `H` over `R`. The published
  `affinePointsBaseChangeMulEquiv` identifies `H(κ)` with the `κ`-points of the special fibre.
  It intertwines the actions by `affinePointsBaseChangeMulEquiv_naturality`, and
  `exists_coboundary_finiteField` applies to the special fibre.

## Lifting along an adically complete surjection

`affinePointMap_surjective_of_isAdicComplete`: let `π : B → κ` be a surjection of
`R`-algebras such that `B` is adically complete for the kernel of `π`. For a smooth affine
`H`, every point of `H(κ)` is the image of a point of `H(B)`. The published
`surjective_changeRing_of_isAdicComplete` lifts points along `B → B ⧸ ker π`, and
`Ideal.quotientKerAlgEquivOfSurjective` identifies `B ⧸ ker π` with `κ`.

## The graded coboundary lemma

For a local `R`-algebra `B` with local structure map:

- `residueAlgHom R B` is the residue map `B → κ_B` as an `R`-algebra map, with kernel the
  maximal ideal (`ker_residueAlgHom`);
- `residueAction ρ` is the induced action of a group `Γ` of `R`-algebra automorphisms of `B` on
  `κ_B`, by Mathlib's `IsLocalRing.ResidueField.mapAlgEquiv`;
- `reduction_conjugate`: reduction to `κ_B` intertwines the actions on points.

`exists_reduction_coboundary`. Let `R` be local with finite residue field and `H` smooth affine
with connected special fibre. Let `B` be a local `R`-algebra, finite over `R`, with local
structure map, complete for its maximal ideal. Let a finite group `Γ` act on `B` by
`R`-algebra automorphisms. Assume `|Γ|` equals the residue degree `[κ_B : κ_R]` and `Γ` acts
faithfully on `κ_B`. Let `c : Γ → H(B)` satisfy the cocycle identity
`c (g h) = c g · (ρ g)(c h)` after reduction to `κ_B`. Then some `f ∈ H(B)` satisfies
`c g ≡ f · (ρ g)(f)⁻¹` after reduction, for every `g`. The reductions form a crossed
homomorphism into `H(κ_B)`, which is a coboundary of some `f₀` by
`exists_coboundary_residue`; then `f₀` lifts to `f ∈ H(B)` by
`affinePointMap_surjective_of_isAdicComplete`.

`finrank_residueField_eq`: if `B` is finite free over the local ring `R` and the maximal ideal
of `B` is generated by that of `R`, then `[κ_B : κ_R] = rank_R B`. This is Mathlib's
`IsLocalRing.finrank_quotient_map`, transported along `B ⧸ 𝔪_R B = κ_B`.

## The congruence filtration

For an ideal `J` of an `R`-algebra `B`, `powReduction H J n` is reduction of points modulo
`J ^ n`.

- `affinePointMap_eq_iff`: two points have the same image under a coefficient map `π` exactly
  when `π` identifies all their coordinates (`affinePointEvaluation_injective`,
  `affinePointEvaluation_map`). As special cases, `powReduction_eq_iff` describes congruence
  modulo `J ^ n` by membership of all coordinate differences in `J ^ n`, and
  `powReduction_one_eq_iff` identifies reduction modulo the first power of the maximal ideal
  with reduction to the residue field. `powReduction_zero` says that reduction modulo `J ^ 0`
  is trivial.
- `exists_affinePoint_of_compatible`: if `B` is `J`-adically complete, a family of points modulo
  the powers `J ^ n`, compatible under the transition maps, comes from a single point of
  `H(B)`. Coordinates are `R`-algebra maps (`affineSchemePointEquiv`), and Mathlib's
  `IsAdicComplete.liftAlgHom` glues the compatible family of algebra maps.
- `exists_limit_partialProd`: if `B` is `J`-adically complete and `b n` lies in the kernel of
  reduction modulo `J ^ n`, the partial products `p (n + 1) = p n · b n` converge: some
  `s ∈ H(B)` satisfies `s ≡ p n` modulo `J ^ n` for every `n`. The reductions of the `p n`
  form a compatible family, because `p (m + k) ≡ p m` modulo `J ^ m`.
- `finite_affinePoints`: for a smooth affine `H` and an `R`-algebra `κ` that is a finite ring,
  `H(κ)` is finite. The coordinate ring of `H`
  is of finite type (it is smooth, `smooth_affineCoordinateRing`), and a point is determined
  by the values of its coordinates on a finite set of generators
  (`AlgHom.ext_of_adjoin_eq_top`).
