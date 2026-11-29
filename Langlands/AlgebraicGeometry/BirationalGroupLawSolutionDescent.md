# Descent of solutions of birational group laws along fpqc morphisms

The module `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionDescent` descends a solution of
a base-changed birational group law, once its group has descended. All schemes are in one
universe `u`.

## Setting

Let `f : X ⟶ S`, `m : BirationalGroupLaw f`, `X₀` an open of `X`, and `p : S' ⟶ S`. Let `σ` be
a solution of the base-changed law `m' p m = m.baseChange (h₀ p)` on `X ×_S S'` (module
`Langlands.AlgebraicGeometry.BirationalGroupLawDescentDatum`) whose domain is the preimage
`U' f p X₀` of `X₀` (hypothesis `hσ`). Let `D : Datum p σ.group` be a descent datum whose overlap
isomorphism agrees with the embeddings of the two base changes of `σ` to the double overlap
(hypothesis `hD`, in the sense of `Solution.Agrees`), and let `s : Solution D` be a solution of
the datum (module `Langlands.GroupScheme.Descent.Data`): a group scheme `s.obj` over `S` with an
isomorphism of group schemes `s.iso` from its base change to `σ.group`, compatible with the
canonical datum and `D`.

## The descended embedding

- `ι''` identifies `U' f p X₀` with `σ.domain`, `π f p X₀` is the projection
  `U' f p X₀ ⟶ X₀`, and `k = ι'' ≫ σ.embedding ≫ s.iso⁻¹` embeds `U' f p X₀` into
  `s.obj ×_S S'`; `j' = k ≫ pr₁` maps it to `s.obj`.
- `j'_coequalizes`: if two test points `u₁`, `u₂` of `U' f p X₀` have the same image in `X₀`,
  then `u₁ ≫ j' = u₂ ≫ j'`. The pair of their images in `S'` is a test point of the double
  overlap; together with their common image in `X` it gives one test point `w` of
  `X ×_S (S' ×_S S')` lying in the domains of both base changes of `σ`. The agreement `hD` says
  that `D.overlap` carries the image of `w` under the first base-changed embedding to its image
  under the second. The compatibility `s.compatible` of the solution with the canonical datum
  and the Library's `canonicalOverlap_fst` turn this into the equality of the two images in
  `s.obj`.
- For `p` flat, surjective and quasi-compact, `π f p X₀` is flat, surjective and quasi-compact
  (a base change of `p`), hence an effective epimorphism (Mathlib). `j` is the descended
  morphism `X₀ ⟶ s.obj` with `π ≫ j = j'` (`π_j`), and `j_comp` shows that it lies over `S`.
- `isPullback_k` and `j_isOpenImmersion`: `k` is the base change of `j` along
  `s.obj ×_S S' ⟶ s.obj` (cancellation of pullback squares), and `k` is an open immersion, so
  `j` is an open immersion by fpqc descent of open immersions
  (`MorphismProperty.of_isPullback_of_descendsAlong` with Mathlib's
  `descendsAlong_isOpenImmersion_surjective_inf_flat_inf_quasicompact'`).
- `j_dense`: every point of `s.obj` lifts to `s.obj ×_S S'`; transporting it to `σ.group`, the
  density of the image of `σ.embedding` gives a generization in the image in the same fibre,
  whose image in `s.obj` lies in the image of `j`, in the same fibre over `S`, and specializes to
  the given point.
- `j_mul_eq`: the compatibility with the law. The test scheme `T` is base changed along `p`
  (`T ×_S S' ⟶ T` is an epimorphism), the test points are lifted to `U' f p X₀` and to the
  domain of the base-changed law (`liftU`), and `σ.mul_eq` is applied there. The inverse of
  `s.iso` is a homomorphism (`MonObj.mul_comp`), the projection of a product in the base change
  is the product of the projections (`baseChange_mul_fst`), and products of points are stable
  under precomposition (`overMul_left_precomp`) and depend only on the underlying morphisms
  (`overMul_left_congr`). The proof is carried out first for an arbitrary structure morphism `h`
  of the test scheme (`j_mul_eq_aux`).

## The descended solution

`solution p σ hσ s hD hX₀ hsm hse hlft hqc : m.Solution`, for `p` flat, surjective and
quasi-compact, `X₀` fibrewise dense over `S` and `s.obj` smooth, separated, locally of finite
type and quasi-compact over `S`, has group `s.obj`, domain `X₀` (`solution_domain`) and
embedding `j`.

## Provenance

This is the last step of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Corollary 2, printed pp. 157–158 (literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`;
printed page `p` is PDF page `p + 7`): once `G'` has descended to `G` with a descent datum
extending the canonical one of `U' = U ⊗_R R'`, the open immersion `U' ⟶ G'` descends to an open
immersion `U ⟶ G` compatible with the group laws (descent of morphisms, BLR §6.1 Theorem 6(a),
printed p. 135). The implementation uses Mathlib's fpqc effective epimorphisms for the descent of
the morphism and Mathlib's fpqc descent of open immersions (Stacks Project, Tag 02L3).
