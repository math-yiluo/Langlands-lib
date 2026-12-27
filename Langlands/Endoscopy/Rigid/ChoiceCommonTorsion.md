# Central point pairs and the quotient comparison for two admissible tori

Module `Langlands.Endoscopy.Rigid.ChoiceCommonTorsion`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, the factor (5.1) is compared at two admissible choices by building one object of
Kaletha's category `𝒯` that receives the objects `[Z → S₁]` and `[Z → S₂]` of the two choices.
The construction is `exists_commonTorsionObject` (module
`Langlands.Endoscopy.Rigid.CommonTorsionObject`); it takes an isomorphism `φ : S₂_K → S₁_K`, a
Galois-stable set `P` of pairs of `K`-points with `x₁ φ(x₂) = 1`, a descent `φ̄` of `φ` to the
quotient tori, and the compatibility `ṡ₂ = ṡ₁ ∘ φ̄_*` of the two endoscopic elements. This module
supplies these inputs when `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` is built from the conjugating isomorphisms
`e`, `e'` of the two choices. All results are derived lemmas, not numbered statements of the
source.

## Setting and notation

- `F` is a field and `K` an `F`-algebra field; base change along `algebraBaseMap F K` is written
  with a subscript `K`. `basePointsEquiv F K S` identifies the `K`-points of an `F`-group scheme
  `S` with the rational points of `S_K`, and `basePoints F K G` identifies the rational points of
  `G_K` with `G(K)`. `affinePointsTarget S i K` is the map on `K`-points induced by a
  homomorphism `i`.
- From the section `Choice` on, `K` is a separable closure of `F`, `dG` is Galois pinning data
  of `G`, and `IsConjugatingIso dG i h e` says that the isomorphism `e` of the pinned torus of `G`
  onto `T_K` is conjugation by `h ∈ G(K)` through the inclusion `i : T → G`. The isomorphisms
  `φ₁ : T ≅ S₁`, `φ₂ : T' ≅ S₂` over `F` satisfy `i_{S₁}(φ₁ t) = y₁⁻¹ i(t) y₁` and
  `i_{S₂}(φ₂ t') = y₂⁻¹ i'(t') y₂` on `K`-points, and `φ` denotes
  `φ₂⁻¹_K ≫ e'⁻¹ ≫ e ≫ φ₁_K : S₂_K → S₁_K`.
- An object `X = [Z_X → S]` of `𝒯` (`TorusObject F`) has the quotient `q : S → S̄`;
  `X.IsValid K` contains that `q` is surjective with kernel the image of `Z_X` on `K`-points. For
  a homomorphism `z : Z → G`, `pointSubgroup K z` is the image of `Z(K)` in `G(K)`.
- In the section `Refinement`, `XH = [H → H̄]` is a reductive object with quotient `q_H`, `s` an
  element of its dual (`ReductiveDualPlus`), and `IsTransportedRefinement hXH s X j̄ sS` says
  that `sS` is the image of `s` for the maximal torus `j̄ : S̄ → H̄`. The isomorphisms `e_H`, `e'_H`
  of the pinned torus of `H` onto `T_{H,K}`, `T'_{H,K}` are conjugation by `h_H`, `h'_H`, and
  `ℓ` maps the cocharacters of the pinned torus of `H` to those of `G`.

## Contents

- `centralPointPairs K iS₁ iS₂`: the set of pairs `(x₁, x₂) ∈ S₁(K) × S₂(K)` with `i_{S₂}(x₂)`
  central in `G(K)` and `i_{S₁}(x₁) = i_{S₂}(x₂)⁻¹`.
- `smul_mem_center_affinePoints`: the Galois action on `G(K)` preserves the centre.
- `centralPointPairs_smul`: `centralPointPairs` is stable under the Galois action.
- `quotient_eq_one_iff_mem_pointSubgroup`: for an object `X` of `𝒯` with `z_X ≫ i_S = ζ ≫ z`
  for an isomorphism `ζ : Z_X ≅ Z`, and `i_S` injective on `K`-points, a point `y ∈ S(K)` has
  `q(y) = 1` if and only if `i_S(y) ∈ pointSubgroup K z`.
- `centralPointPairs_comparison`: if `i_{S₁}` is injective on `K`-points, then
  `x₁ · φ(x₂) = 1` for every pair `(x₁, x₂)` in `centralPointPairs`, the points read as rational
  points of `S₁_K`, `S₂_K`.
- `comparison_quotient_eq_one`: let `X₁`, `X₂` be valid objects of `𝒯` with `z_{Xᵢ} ≫ i_{Sᵢ} =
  ζᵢ ≫ z` for a central `z : Z → G` and isomorphisms `ζᵢ : Z_{Xᵢ} ≅ Z`, and let `i_{S₁}`,
  `i_{S₂}` be injective on `K`-points. Then `φ` maps the kernel of `q₂_K` on rational points
  into the kernel of `q₁_K`.
- `exists_quotientIso_comparison` (`F` of characteristic zero): under the same hypotheses there
  is an isomorphism `φ̄ : S̄₂_K ≅ S̄₁_K` with `q₂_K ≫ φ̄ = φ ≫ q₁_K`.
- `baseChange_comp_eq_of_cocharacters`: if `y ≫ e_H ≫ f_K = ℓ(y) ≫ e` and
  `y ≫ e'_H ≫ f'_K = ℓ(y) ≫ e'` for all cocharacters `y` of the pinned torus of `H`, then
  `f'_K ≫ e'⁻¹ ≫ e = e'_H⁻¹ ≫ e_H ≫ f_K`.
- `groupHom_comp_quotient_of_torusIso`: if `f_c ≫ φ = ψ ≫ f` for isomorphisms `φ : T ≅ S`,
  `ψ : T_H ≅ T'_H` with `ψ ≫ i'_H = i_H`, and `(f ≫ q) ≫ j̄ = i'_H ≫ q_H`, then
  `(f_c ≫ φ ≫ q) ≫ j̄ = i_H ≫ q_H`.
- `quotient_comp_innerIso_of_choices`: with `e`, `e'`, `e_H`, `e'_H` as above, the maps
  `fᵢ : T_{H,i} → Tᵢ` (`f₂` an isomorphism) and `φᵢ : Tᵢ ≅ S_{Xᵢ}`, `j̄ᵢ : S̄ᵢ → H̄` with
  `(fᵢ ≫ φᵢ ≫ qᵢ) ≫ j̄ᵢ = i_{H,i} ≫ q_H`, one has
  `q₂_K ≫ j̄₂_K ≫ Int(q_H(h_H h'_H⁻¹)) = (φ ≫ q₁_K) ≫ j̄₁_K`.
- `transportedRefinement_quotient_comparison`: under the hypotheses of
  `quotient_comp_innerIso_of_choices`, if `sS₁`, `sS₂` are the images of `s` for `j̄₁`, `j̄₂` and
  `φ̄ : S̄₂_K ≅ S̄₁_K` satisfies `q₂_K ≫ φ̄ = φ ≫ q₁_K`, then `sS₂(ν) = sS₁(ν ≫ φ̄)` for every
  cocharacter `ν` of `S̄₂_K`, both read on the classes `YbarPlus.mk` of the cocharacters.

## Proof

- `smul_mem_center_affinePoints`: for `g` central and `h ∈ G(K)`, write `h = σ(σ⁻¹ h)` and use
  that `σ` acts by group automorphisms.
- `centralPointPairs_smul`: the maps on `K`-points induced by the `F`-homomorphisms `i_{S₁}`,
  `i_{S₂}` commute with the Galois action (`affinePointsTarget_smul`, module
  `Langlands.Endoscopy.Rigid.Cohomology`), and `σ` preserves the centre and inverses.
- `quotient_eq_one_iff_mem_pointSubgroup`: by `X.IsValid K` the kernel of `q` on `K`-points is
  the image of `Z_X(K)`. A point `z_X(w)` maps to `i_S(z_X(w)) = z(ζ(w))`; conversely, if
  `i_S(y) = z(w)`, then `i_S(z_X(ζ⁻¹ w)) = z(w) = i_S(y)`, and injectivity gives
  `y = z_X(ζ⁻¹ w)`.
- `centralPointPairs_comparison`: after `basePointsEquiv` and the injective map `i_{S₁}`, the
  claim reads `i_{S₁}(x₁) · i_{S₁}(φ(x₂)) = 1`. By `affinePointsTarget_comparison` (module
  `Langlands.Endoscopy.Rigid.ChoiceTorusPoints`), `i_{S₁}(φ(x₂)) = a i_{S₂}(x₂) a⁻¹` with
  `a = y₁⁻¹ h h'⁻¹ y₂`; as `i_{S₂}(x₂)` is central this is `i_{S₂}(x₂)`, and
  `i_{S₁}(x₁) = i_{S₂}(x₂)⁻¹`.
- `comparison_quotient_eq_one`: transported to `K`-points by `basePointsEquiv_map_baseChange`
  (module `Langlands.Endoscopy.Rigid.QuotientTorusDescent`), a point `x` of the kernel of `q₂`
  has `i_{S₂}(x) ∈ pointSubgroup K z` (`quotient_eq_one_iff_mem_pointSubgroup`), hence central
  (`pointSubgroup_le_center`). So `i_{S₁}(φ(x)) = a i_{S₂}(x) a⁻¹ = i_{S₂}(x)` lies in
  `pointSubgroup K z`, and `quotient_eq_one_iff_mem_pointSubgroup` for `X₁` gives
  `q₁(φ(x)) = 1`.
- `exists_quotientIso_comparison`: `exists_baseChange_descent_iso` (module
  `Langlands.Endoscopy.Rigid.QuotientTorusDescent`) descends an isomorphism of tori that carries
  the kernel of one surjection onto tori into the kernel of the other, in both directions; it is
  applied to `φ` with inverse `φ₁⁻¹_K ≫ e⁻¹ ≫ e' ≫ φ₂_K`, and the two kernel conditions are
  `comparison_quotient_eq_one` for `(X₁, X₂)` and for `(X₂, X₁)`.
- `baseChange_comp_eq_of_cocharacters`: after moving `e'_H⁻¹` to the other side, both sides are
  homomorphisms out of the split pinned torus of `H`, so it suffices to compare them on
  cocharacters (`IsSplitTorus.hom_ext_of_cocharacters_over_field`); there both equal
  `ℓ(y) ≫ e` by the two hypotheses.
- `groupHom_comp_quotient_of_torusIso`: rewrite `f_c ≫ φ` as `ψ ≫ f`, apply the hypothesis on
  `f ≫ q`, and then `ψ ≫ i'_H = i_H`.
- `quotient_comp_innerIso_of_choices`: put `a = (φ₂⁻¹ ≫ f₂⁻¹)_K`. Then `q₂_K = a ≫ (f₂ ≫ φ₂ ≫
  q₂)_K`, and by `baseChange_comp_eq_of_cocharacters` `φ ≫ q₁_K = a ≫ e'_H⁻¹ ≫ e_H ≫
  (f₁ ≫ φ₁ ≫ q₁)_K`. The base change of the hypotheses on `j̄ᵢ` turns the left side into
  `a ≫ i_{H,2,K} ≫ Int(h_H h'_H⁻¹) ≫ q_{H,K}` (using that `q_H` carries `Int(g)` to `Int(q_H g)`,
  `GroupScheme.innerIso_hom_comp` in module `Langlands.GroupScheme.ConjugacyBaseChange`) and
  the right side into `a ≫ (e'_H⁻¹ ≫ e_H) ≫ i_{H,1,K} ≫ q_{H,K}`. These agree by
  `groupHom_comp_inclusion_eq_innerIso` (module `Langlands.Endoscopy.Rigid.ChoiceTorusPoints`)
  for `e_H`, `e'_H`.
- `transportedRefinement_quotient_comparison`: `comp_innerIso_eq_of_baseChange_comp` (module
  `Langlands.Endoscopy.Rigid.QuotientTorusDescent`) cancels the surjection `q₂_K` from the
  identity of `quotient_comp_innerIso_of_choices`, rewritten with `hφb`, and gives
  `j̄₂_K ≫ Int(q_H(h_H h'_H⁻¹)) = φ̄ ≫ j̄₁_K`. So `j̄₁ ∘ φ̄` and `j̄₂` are conjugate in `H̄(K)`, and
  `IsTransportedRefinement.apply_mk_of_conj` (same module) gives `sS₂(ν) = sS₁(ν ≫ φ̄)`.
