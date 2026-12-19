# Weight-fibre determinant characters over the ground field

Module `Langlands.GroupScheme.Lie.WeightFibreCharacter`.

## Setting

`k` is a field, `G` an affine group scheme locally of finite type over `k`, `M` an affine group
scheme over `k` with a homomorphism `l : M ⟶ G`, and `a : A ⟶ M` a central homomorphism from a
split torus `A`. Through `l` and the adjoint representation, `M` acts on `Lie G`; `A` acts
semisimply, and since `a` is central each weight space `𝔤_β` of `A` is stable under `M`.

## Results

- `finite_weightSpace_ne_bot`: for a split torus `S` and `i : S ⟶ G`, the set of characters `α`
  of `S` with `weightSpace i α ≠ ⊥` is finite. This is the independence of the weight spaces of a
  split torus in the finite-dimensional space `Lie G`
  (`isInternal_weightSpace_of_isSplitTorus`).
- `weightFibreCharacter l a hA ha β`: the rational character `det(Ad_M | 𝔤_β)` of `M` over `k`,
  the determinant of `M` acting through `l` and the adjoint representation on the `β`-weight
  space `𝔤_β` of `A` in `Lie G`.
- `weightFibreCharacter_restrict`: for every split torus `S`, every `s : S ⟶ M` and every
  `j : A ⟶ S` with `j ≫ s = a`,

  `det(Ad_M | 𝔤_β)|_S = ∑_{α : j ≫ α = β} dim 𝔤_α · α`,

  the sum running over the characters `α` of `S` lying over `β`, with `𝔤_α` the `α`-weight space
  of `S` acting on `Lie G` through `s ≫ l`. The sum is a `finsum`; only finitely many terms are
  nonzero by the previous result.
- `exists_weightFibreCharacter`: the same restriction formula, stated as the existence of such a
  character.

This is the case `K = k` of `LeviWeightFibreDeterminantStatement`, stated without base change, so
that it applies to group schemes over `k` themselves rather than to their base change along
`k → k`.

## Proof

`weightFibreCharacter` is the determinant character of `M` on the stable subspace `𝔤_β`,
`Lie.stableDeterminantCharacter`, with stability from
`isAdjointStable_weightSpace_of_isCentral`. Given `S`, `s`, `j` with `j ≫ s = a`, the weight space
`𝔤_β` of `A` acting through `a ≫ l = j ≫ s ≫ l` is the sum of the weight spaces of `S` over `β`
(`weightSpace_comp_eq_iSup`). `exists_weightBasis_of_eq_iSup` then gives a basis of `𝔤_β`
consisting of `S`-weight vectors whose weights add up to the right-hand side, and
`Lie.characterRestrict_stableDeterminantCharacter` identifies the restriction of the determinant
character to `S` with the sum of these weights. The argument is that of
`leviWeightFibreDeterminant` with the base change removed.
