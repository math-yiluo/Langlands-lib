# The comparison of two admissible tori on `K`-points

Module `Langlands.Endoscopy.Rigid.ChoiceTorusPoints`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, two maximal tori `S₁`, `S₂` of `G`, identified over `F` with the tori of two
admissible choices, are compared through the isomorphism `φ : S₂_K → S₁_K` obtained from the
conjugating isomorphisms of the choices. This module computes `φ` on `K`-points: through the
inclusions into `G`, it is conjugation by an explicit element of `G(K)`. It is a derived lemma,
not a numbered statement of the source; it supplies the compatibility of `φ` with the pairs of
central points used to build a common object of Kaletha's category `𝒯`
(`exists_commonTorsionObject`, module `Langlands.Endoscopy.Rigid.CommonTorsionObject`).

## Setting and notation

- `F` is a field and `K` an `F`-algebra field; base change along `algebraBaseMap F K` is written
  with a subscript `K`. `basePointsEquiv F K S` identifies the `K`-points of an `F`-group scheme
  `S` with the rational points of `S_K`, and `basePoints F K G` identifies the rational points
  of `G_K` with `G(K)`.
- `affinePointsTarget S i K` is the map on `K`-points induced by a homomorphism `i`, and
  `innerIso g` is the inner automorphism of `G_K` given by a rational point `g`.
- In the second part `K` is a separable closure of `F`, `dG` is Galois pinning data of `G`, and
  `IsConjugatingIso dG i h e` says that the isomorphism `e` of the pinned torus of `G` onto `T_K`
  is conjugation by `h ∈ G(K)` through the inclusion `i : T → G`.

## Contents

- `basePoints_baseChange_map`: for `i : S → G` and a rational point `z` of `S_K`, `basePoints`
  sends `z` followed by `i_K` to `i(y)`, where `y ∈ S(K)` corresponds to `z`.
- `affinePointsTarget_of_comp_innerIso`: if a homomorphism `m : T'_K → T_K` satisfies
  `m ≫ i_K = i'_K ≫ Int(g)` for inclusions `i : T → G`, `i' : T' → G`, then
  `i(m(x)) = g i'(x) g⁻¹` for every `x ∈ T'(K)`, where `g` is read in `G(K)` through
  `basePoints`.
- `groupHom_comp_inclusion_eq_innerIso`: if `e`, `e'` are conjugation by `h`, `h'` from the
  pinned torus onto `T_K`, `T'_K`, then `(e'⁻¹ ≫ e) ≫ i_K = i'_K ≫ Int(h h'⁻¹)`.
- `affinePointsTarget_comparison`: with `e`, `e'` as above, let `φ₁ : T ≅ S₁` and `φ₂ : T' ≅ S₂`
  be isomorphisms over `F` and `i_{S₁} : S₁ → G`, `i_{S₂} : S₂ → G` homomorphisms with
  `i_{S₁}(φ₁ t) = y₁⁻¹ i(t) y₁` for all `t ∈ T(K)` and `i_{S₂}(φ₂ t') = y₂⁻¹ i'(t') y₂` for all
  `t' ∈ T'(K)`. Then `φ = φ₂⁻¹_K ≫ e'⁻¹ ≫ e ≫ φ₁_K : S₂_K → S₁_K` satisfies
  `i_{S₁}(φ(x)) = a i_{S₂}(x) a⁻¹` with `a = y₁⁻¹ h h'⁻¹ y₂`, for every `x ∈ S₂(K)`.

## Proof

- `basePoints_baseChange_map` rewrites `basePoints` as the coefficient-change equivalence
  (`basePoints_eq_baseChangeCoeffEquiv'`) and applies
  `GaloisPointComparison.baseChangeCoeffEquiv_map`.
- `affinePointsTarget_of_comp_innerIso`: by `basePoints_baseChange_map`, both sides are images
  under `basePoints` of rational points of `G_K`; the left side is the point of `T'_K` followed by
  `m ≫ i_K`, which the hypothesis turns into `i'_K ≫ Int(g)`. The composite of a point with
  `Int(g)` is `g · (point) · g⁻¹` (`GroupScheme.comp_innerIso_hom`, after identifying the
  constant point of `g` with `g`), and `basePoints` is multiplicative.
- `groupHom_comp_inclusion_eq_innerIso`: `IsConjugatingIso.groupHom_comp_baseChange_eq` (module
  `Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof`) gives
  `e ≫ i_K = j ≫ Int(h)` and, inverted by `groupHom_inv_comp_eq_of_comp_eq`,
  `e'⁻¹ ≫ j = i'_K ≫ Int(h')⁻¹`, where `j` is the inclusion of the pinned torus. Composing and
  using `Int(h h'⁻¹) = Int(h'⁻¹) ≫ Int(h)` (`innerIso_mul_hom`) gives the claim.
- `affinePointsTarget_comparison`: put `t' = φ₂⁻¹(x) ∈ T'(K)`, so `φ₂(t') = x`
  (`affinePointsTarget_inv_hom`), and let `r` be the image of `t'` under `e'⁻¹ ≫ e`. By
  `basePointsEquiv_symm_affinePointsTarget` (module `Langlands.Endoscopy.Rigid.CommonTorsionTwist`)
  the point `φ(x)` is `φ₁` of the `K`-point corresponding to `r`. The hypothesis on `φ₁` gives
  `i_{S₁}(φ(x)) = y₁⁻¹ i(r) y₁`, and `affinePointsTarget_of_comp_innerIso` with
  `groupHom_comp_inclusion_eq_innerIso` gives `i(r) = (h h'⁻¹) i'(t') (h h'⁻¹)⁻¹`. Finally the
  hypothesis on `φ₂` gives `i'(t') = y₂ i_{S₂}(x) y₂⁻¹`, and the identity follows in the group
  `G(K)`.
