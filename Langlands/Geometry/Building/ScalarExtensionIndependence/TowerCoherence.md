# Coherence of the tower comparisons of base changes

This module proves that the tower comparisons of base changes of a commutative group scheme
along a tower of base maps are coherent: for three successive stages, the two ways of
identifying the base change to the last stage with an iterated base change agree.

## Statements

- `Langlands.GroupScheme.towerIsoOf_hom_fst_fst`: for `j : S_K ⟶ S_L`, `b_L : S_L ⟶ B` and
  `b_K = j ≫ b_L`, the comparison `StarActionFiniteStage.towerIsoOf b_L j T b_K _` from `T_{b_K}`
  to `(T_{b_L})_j`, followed by the two first projections `(T_{b_L})_j → T_{b_L} → T`, is the
  first projection `T_{b_K} → T`.
- `Langlands.GroupScheme.baseChange_map_left_fst`: the base change of a homomorphism
  `f : T ⟶ U` along `b` commutes with the first projections `T_b → T` and `U_b → U`.
- `Langlands.GroupScheme.towerIsoOf_coherence`: for base maps `S₃ → S₂ → S₁ → B` with the
  composites `b₂`, `b₃` and `j₁₃`, the comparison `T_{b₃} ≅ (T_{b₁})_{j₁₃}` followed by
  `(T_{b₁})_{j₁₃} ≅ ((T_{b₁})_{j₁₂})_{j₂₃}` equals the comparison `T_{b₃} ≅ (T_{b₂})_{j₂₃}`
  followed by the base change along `j₂₃` of the comparison `T_{b₂} ≅ (T_{b₁})_{j₁₂}`.
- `Langlands.GroupScheme.torusTowerIso_coherence`: the field case. For fields
  `k ⊆ ℓ ⊆ K ⊆ L` (with all scalar towers) and a commutative group scheme `T` over `k`,

  `(torusTowerIso k ℓ L T).hom ≫ (torusTowerIso ℓ K L T_ℓ).hom =
    (torusTowerIso k K L T).hom ≫ (base change along Spec L ⟶ Spec K of (torusTowerIso k ℓ K T).hom)`,

  both sides being isomorphisms `T_L ≅ ((T_ℓ)_K)_L`.

## Proof

For `b_K = j ≫ b_L`, the comparison `towerIsoOf` in the first lemma is induced
by `baseChangeCompIso` from the direct base change to the iterated base change.
The proof precomposes `baseChangeCompIso_inv_fst` with the forward comparison
and cancels the comparison with its inverse. The second lemma uses the defining
property of `Over.pullback` on morphisms.

For the coherence, both sides are morphisms of group schemes, so it suffices to compare their
underlying morphisms of schemes over `S₃`. The target is an iterated pullback, so the
comparison is reduced, by the universal property of pullbacks three times, to its components
in `T`, `S₁`, `S₂` and `S₃`. The component in `T` follows from the first lemma (applied four
times) and the second lemma; the components in the base schemes follow from the fact that each
comparison is a morphism over its base (`Over.w`) and the pullback squares
(`pullback.condition`). The field case specializes this to the maps `algebraBaseMap` with the
equalities `algebraBaseMap_comp_algebraBaseMap`.
