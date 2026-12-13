# Local Hilbert symbols of a number field

Let `K` be a number field, let `n` be positive (`[NeZero n]`), and let
`hζ : (primitiveRoots n K).Nonempty`, so `K` contains a primitive `n`-th root of
unity. For `a b : Kˣ`, the module `Langlands.KTheory.NumberFieldHilbertSymbol`
defines the local Hilbert symbol of `a` and `b` at every place of `K`. All of these
symbols take values in one group, the global group `rootsOfUnity n K`.

## Transport of roots of unity

`primitiveRoots_nonempty_of_injective` maps a primitive `n`-th root of unity along an
injective ring homomorphism. For a field homomorphism `f : F →+* E` and
`hζ : (primitiveRoots n F).Nonempty`, `rootsOfUnityEquivOfRingHom f hζ` is Mathlib's
`rootsOfUnityEquivOfPrimitiveRoots f.injective hζ`, the isomorphism
`rootsOfUnity n F ≃* rootsOfUnity n E` given by applying `f`. The ring structures
on both groups come from the field structures. This matters for completions,
where instance search finds the ring structure of the uniform completion, a
different term that is only definitionally equal to the one from the field structure. `coe_rootsOfUnityEquivOfRingHom_apply` and
`rootsOfUnityEquivOfRingHom_symm_apply` say that the isomorphism and its inverse
are compatible with `f`. Every local symbol below is computed in a completion or in
`ℝ` or `ℂ` and then carried back to `rootsOfUnity n K` by the inverse of this
isomorphism for the embedding of `K`.

## Finite places

Let `v : HeightOneSpectrum (𝓞 K)` be a finite place. The completion is the
absolute-value completion `(NumberField.HeightOneSpectrum.adicAbv K v).Completion`.
Its valuation relation is `finitePlaceLocalArtinCompletionValuativeRel v`, and its
nonarchimedean local field structure is
`finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v`. These are the
structures used by the finite-place local Artin map in
`Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction`,
and `Langlands.ClassFieldTheory.Global.Artin.FiniteCompletion` supplies them
as `completionValuativeRel` and `completionLocalField` for local use. Since `K` embeds in the completion, the
completion also contains a primitive `n`-th root of unity
(`primitiveRoots_finitePlaceCompletion_nonempty`).

`finiteHilbertSymbol hζ v a b` maps `a` and `b` to units of the completion by
`algebraMap K _`. It then evaluates `hilbertNormResidue` on these images and
applies the inverse of `rootsOfUnityEquivOfRingHom (algebraMap K _) hζ`. The
arithmetic Hilbert norm-residue symbol `hilbertNormResidue` evaluates the Kummer
character of the second argument at the arithmetic Artin symbol of the first.

- `algebraMap_finiteHilbertSymbol` says that the completion embedding sends
  `finiteHilbertSymbol hζ v a b` to the Hilbert norm-residue symbol of the images
  of `a` and `b`. `finiteHilbertSymbol_eq_iff` says that it is the only element of
  `rootsOfUnity n K` with this image.
- `algebraMap_finiteHilbertSymbol_eq_div` gives the Artin formula. Let `E` be a
  finite abelian extension of the completion, and let `β : E` satisfy
  `β ^ n = b` in `E`. Then the image of the symbol in `E` is
  `arithmeticFiniteArtin _ E a β / β`, where `a` stands for its image in the
  completion. The proof rewrites by `algebraMap_finiteHilbertSymbol` and then
  applies `algebraMap_hilbertNormResidue`.
- In `Langlands.ClassFieldTheory.Global.Artin.FiniteCompletion`,
  `finitePlaceLocalArtinInput_units_map_algebraMap` compares completions. The
  `v`-component of the principal idèle of `a` lies in Mathlib's
  `v.adicCompletion K`. The local Artin map moves it into
  `(adicAbv K v).Completion` by `finitePlaceLocalArtinInput v`, and the result is
  the image of `a` used by `finiteHilbertSymbol`. The proof goes through the
  inverse of `finitePlaceCompletionUnitsContinuousMulEquiv v`. The two embeddings
  of `K` agree because `finitePlaceCompletionRingHom` extends
  `FinitePlace.embedding v` (`finitePlaceCompletionRingHom_coe`).

## Infinite places

Let `w : InfinitePlace K`. Only the field structure of `K` is needed here.

- If `w` is real and `K` contains a primitive `n`-th root of unity, then its image
  under the real embedding `InfinitePlace.embedding_of_isReal hw : K →+* ℝ` is a
  primitive `n`-th root of unity in `ℝ`. So `n = 1` or `n = 2` by
  `exists_isPrimitiveRoot_real_iff` (`eq_one_or_eq_two_of_isReal`).
- `realPlaceHilbertSymbol hζ hw a b` evaluates `realHilbertSymbol n` at the images
  of `a` and `b` under the real embedding. The order condition is the one supplied
  by `eq_one_or_eq_two_of_isReal`. The value is carried back to
  `rootsOfUnity n K` along the same embedding.
  `coe_realPlaceHilbertSymbol` gives its value in `K`. The value is `-1` if
  `n = 2` and both real images are negative, and `1` otherwise. Since
  `1 ≠ -1` in `K`, `coe_realPlaceHilbertSymbol_eq_neg_one_iff` says that the value
  is `-1` exactly in that case. The proof applies the real embedding, which is
  injective, and uses `realHilbertSymbol_coe`.
- `complexPlaceHilbertSymbol hζ w a b` evaluates `complexHilbertSymbol n` at the
  images of `a` and `b` under `w.embedding : K →+* ℂ` and carries the value back
  along `w.embedding`. It is `1` (`complexPlaceHilbertSymbol_apply`).
- `infiniteHilbertSymbol hζ w a b` is the real-place symbol if `w` is real and the
  complex-place symbol otherwise. At a real place,
  `infiniteHilbertSymbol_of_isReal`, `coe_infiniteHilbertSymbol_of_isReal` and
  `coe_infiniteHilbertSymbol_eq_neg_one_iff_of_isReal` give the sign evaluation.
  At a complex place it is `1` (`infiniteHilbertSymbol_of_isComplex`).

## Sources and normalization

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
Mathématiques de l'IHÉS 35 (1968), 5–70, §7, printed p. 186 (PDF p. 30). Literature
ID `moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`. Moore writes
`E_v` for the roots of unity in the completion `k_v`, `n(v)` for its order, `E` for
the roots of unity of the global field and `n` for their order. He defines the norm
residue symbol by `(a, b)_v = s_v(b)(φ_v(a))`, the Kummer character of `b` at the
reciprocity image of `a`. He sets `b_v(x, y) = f(v)((x, y)_v)`, where `f(v)` is the
`m(v)`-th power map `E_v → E` and `m(v) = n(v)/n`. So all local symbols take values
in the global group `E`, and he notes that `b_v = 1` at complex places.

This module fixes one positive `n` with a primitive `n`-th root of unity in `K`. It
uses the `n`-th symbol at every place, with values in `rootsOfUnity n` of the
completion, `ℝ` or `ℂ`. The embedding of `K` identifies that group with
`rootsOfUnity n K`, so the identification with the global group is the inverse of
this isomorphism and needs no power map. When `n` is the order of the full group of
roots of unity in `K`, the two normalizations agree by the power compatibility
`((a, b)_{mn})^m = (a, b)_n` of norm residue symbols. This module does not prove
that compatibility. The real-place formula is the sign formula of
`realHilbertSymbol`, and the complex value is `complexHilbertSymbol`, which is
trivial.

John Milnor, *Introduction to Algebraic K-Theory* (1971), §15, Remarks 15.9–15.10,
printed pp. 151–152 (PDF pp. 153–154). Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`. Milnor fixes the
arithmetic convention in which the first argument acts on a radical of the second,
which `hilbertNormResidue` follows.
