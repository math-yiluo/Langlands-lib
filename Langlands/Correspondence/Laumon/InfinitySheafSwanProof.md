# Proof of the Swan conductor at `∞` of the projective line

Module `Langlands.Correspondence.Laumon.InfinitySheafSwanProof`, namespace
`Langlands.Henniart.Laumon`. The theorem `infinitySheafSwan` proves `InfinitySheafSwanStatement`
(module `Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs`) at its universe
parameter `u`.

## The statement

Let `k` be a finite field, `ℓ ≠ char k` a prime, `P = fourierDualCompletion k` the projective
line `ℙ¹_k`, `A = fourierLine k` the affine line and `j = fourierDualChart k : A → P` the affine
chart. Let `K ∈ Dᵇc(P)⟦ℚ̄_ℓ⟧` and `n ∈ ℤ`. Then

`sheafSwan P ℓ (𝓗ⁿK) ∞ = ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ (j^*K) n)`,

where `∞ = fourierDualInfinity k`. This follows G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
(2.2.1), p. 155: the local terms of a sheaf at a closed point depend only on its restriction to
the henselian trait there. The local monodromy at `∞` is that of (2.1.1), p. 151, and the Swan
conductor is `s(V)` of (2.1.2.5), p. 152. On the left, `sheafSwan` reads the local monodromy of
`𝓗ⁿK` at a place of `K(P)^sep` above `∞` through a completion datum (module `EulerPoincare`).
On the right, `infinityMonodromy` (module `FourierRanks`) is the monodromy of the pullback
`infinityEndSheaf k ℓ (j^*K) n` of `𝓗ⁿ(j^*K)` to the punctured henselian trait
`Spec (endField k)` at `∞` of `A`, restricted along `completionRestriction k` to the absolute
Galois group of `k((t))`, `t = 1/x`.

## Auxiliary declarations

- An instance, `fourierDualCompletion_smoothOfRelativeDimension`: `P` is smooth of relative
  dimension one over `k`. The structure morphism of `P` is that of `ℙ¹_k` followed by the
  identity, and `ℙ¹_k` is smooth of relative dimension one (weil-conjectures,
  `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth`).
- `endProjectivePoint_infinity_mem_finitePoints`: for finite `k` this point has finite residue
  field. It is the image of the section `ProjectiveLine.infinity` of `P → Spec k`
  (`Scheme.Hom.mem_finitePoints_of_comp_eq_id` of weil-conjectures).
- `specMap_comp_fromSpecStalk_genericPoint_infinity`: let `W` be a nonempty open of `P` and `Q`
  a place. Let `ι₀` be an embedding of the decomposition field `K(P)_Q` into `k((t))` whose
  restriction to `K(P)` is `infinityLaurentHom k` (module `InfinityFunctionField`). Then the
  point `Spec k((t)) → Spec K(P) → P` given by `ι₀|_{K(P)}` and the generic point equals
  `endCompletionMap k` (the spectrum of `endField k ⊆ k((t))`, module `CompletionLisse`),
  followed by `puncturedEndToLine k .infinity` and `j`. The ring map `ι₀|_{K(P)}` is
  `infinityFunctionFieldHom k` followed by `endField k ⊆ k((t))`, so
  `specMap_infinityFunctionFieldHom` applies.
- `infinityLaurentPullbackIso` (a definition): let `U` be an open of `P` and
  `m : Spec k((t)) → U` a point with `m` followed by `U → P` equal to
  `endCompletionMap k ≫ puncturedEndToLine k .infinity ≫ j`. Then `m^*((𝓗ⁿK)|_U)` is
  isomorphic to `(endCompletionMap k)^*(infinityEndSheaf k ℓ (j^*K) n)`. The isomorphism
  composes the isomorphisms of pullbacks along composites (`adicUpperStarComp`) and along equal
  maps (`adicUpperStarCongr`). It also uses the commutation of cohomology sheaves with pullback
  along `j`, `j^*𝓗ⁿK ≅ 𝓗ⁿ(j^*K)` (`curveCohomologySheafUpperStarIso`, module
  `CohomologySheafRestriction`).

## Proof of `infinitySheafSwan`

1. **A place above `∞`.** By `endProjectivePoint_infinity` in `EndProjectiveStalk`,
   `fourierDualInfinity k` equals `endProjectivePoint k .infinity`.
   Choose an affine open `W ∋ ∞` of `P` (`exists_isAffineOpen_mem_and_subset`). Since `P` is a
   smooth curve, `R = Γ(P, W)` is a Dedekind domain
   (`isDedekindDomain_of_smoothOfRelativeDimension_one`, module
   `PointCompletionChoiceExistence`), and its fraction field is `K(P)`
   (`functionField_isFractionRing_of_isAffineOpen`). The prime `p` of `∞` in `R` is nonzero
   (`primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one`), and it is maximal because `∞` has
   finite residue field (`IsAffineOpen.isMaximal_primeIdealOf` of weil-conjectures). The map
   from `R` to its integral closure `B` in `K(P)^sep` is injective, because
   `R → K(P) → K(P)^sep` is. By lying over for the integral extension `B` of `R`
   (`Ideal.exists_ideal_over_maximal_of_isIntegral`), there is a maximal ideal `Q` of `B` with
   `Q ∩ R = p`.
2. **A completion datum at `Q` through the end field.** The embedding
   `infinityLaurentHom k : K(P) → k((t))` has dense range (`denseRange_infinityLaurentHom`).
   On `R` it has valuation `≤ 1`, with `< 1` exactly on `p`
   (`valued_v_infinityLaurentHom_section`). `exists_placeCompletion_of_embedding` (module
   `PlaceCompletionOfEmbedding`) gives a completion datum `D` at `Q` with residue field `k`,
   whose embedding `ι₀ : K(P)_Q → k((t))` restricts to `infinityLaurentHom k` on `K(P)`.
   With `W` and `Q`, this gives a `PointCompletionChoice` `c` at `∞`.
3. **The left side as a completion Swan conductor.** Apply the theorem `localTermsStatement`
   (module `LocalTermsProof`) to `P`. It gives a nonempty open `U` of `P` on which `𝓗ⁿK` is
   lisse. On it, `sheafSwan P ℓ (𝓗ⁿK) ∞ = lissePointSwan P ℓ U (𝓗ⁿK|_U) ∞`. Because `∞` has
   finite residue field, that value is `completionSwan U ℓ (𝓗ⁿK|_U) D` for the choice `c`.
4. **The Laurent series point.** By `completionSwan_eq_ladicSwan_laurentPoint` (module
   `CompletionSwanLaurent`), this equals the Swan conductor of the monodromy of the pullback of
   `𝓗ⁿK|_U` to the point `D.laurentPoint U : Spec k((t)) → U`. That point followed by
   `U → P` is the spectrum of `ι₀|_{K(P)}` followed by the generic point
   (`PlaceCompletionDatum.laurentPoint_ι`). By
   `specMap_comp_fromSpecStalk_genericPoint_infinity`, it is therefore
   `endCompletionMap k ≫ puncturedEndToLine k .infinity ≫ j`.
5. **The right side.** `infinityEndSheaf k ℓ (j^*K) n` is lisse (`infinityEndLisse`, module
   `InfinityEndLisseProof`), so `infinityMonodromy k ℓ (j^*K) n` is the monodromy of this lisse
   sheaf restricted along `completionRestriction k`. By `endCompletionMonodromyEquiv` (module
   `CompletionLisse`) and `ladicSwan_eq_of_equiv`, its Swan conductor is that of the monodromy
   of the pullback of `infinityEndSheaf k ℓ (j^*K) n` along `endCompletionMap k`.
6. **Comparison.** By step 4, `infinityLaurentPullbackIso` applies to `m = D.laurentPoint U`.
   It is an isomorphism between the two pullbacks to `Spec k((t))` of steps 4 and 5. The
   monodromy functor of `k((t))` turns it into an equivalence of representations, and
   `ladicSwan_eq_of_equiv` concludes.

The route differs from Laumon's text only in bookkeeping. The Library's `sheafSwan` is defined
with a choice of lisse open, affine neighbourhood, place and completion datum. `LocalTermsStatement`
lets the proof pick the completion datum. It picks one that extends the completion of the end
field at `∞`, so that both sides become the monodromy of pullbacks of `𝓗ⁿK` to the same point
`Spec k((t)) → P`.

## Axioms

`infinitySheafSwan` is a theorem at universe `u`. It depends only on `propext`,
`Classical.choice` and `Quot.sound`.
