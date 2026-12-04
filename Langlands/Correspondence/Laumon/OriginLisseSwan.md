# The Swan conductor at the origin of a lisse sheaf on `𝔾_m`

Module `Langlands.Correspondence.Laumon.OriginLisseSwan`, namespace
`Langlands.Henniart.Laumon`. The module states `OriginLisseSwanStatement`, and the theorem
`originLisseSwan` proves it at its universe parameter `u`.

## The statement `OriginLisseSwanStatement`

Let `k` be a finite field, `ℓ ≠ char k` a prime, `A = affineLine k` the affine line,
`𝔾_m = gmOpen k` its open complement of the origin and `F` a lisse `ℓ`-adic sheaf on `𝔾_m`. Then

`lissePointSwan A ℓ 𝔾_m F 0 = ladicSwan (MonoidHom.id _) ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.upperStar ℓ (puncturedEndToGm k .zero))).restrict (completionRestriction k))`,

where `0 = fourierPoint k 0`. This follows G. Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.2.1), p. 155:
the local terms of a sheaf at a closed point depend only on its restriction to the henselian
trait there. The local monodromy at `0` is that of (2.1.1), p. 151, and the Swan conductor is
`s(V)` of (2.1.2.5), p. 152.

On the left, `lissePointSwan` (module `EulerPoincare`) reads the local monodromy of `F` at a
place of `K(A)^sep` above `0` through a completion datum. On the right,
`F.upperStar ℓ (puncturedEndToGm k .zero)` is the pullback of `F` to the punctured henselian
trait `Spec (endField k)` at the origin. Its field monodromy is restricted along
`completionRestriction k` to the absolute Galois group of `k((x))`. Both numbers are Laumon's
`s_0(F)`, the Swan conductor of the `G_0`-module `F_{η̄_0}`. They read the same decomposition
group at `0` through two identifications with the Galois group of a Laurent series field.
`InfinitySheafSwanStatement` (module `AffineLineEulerPoincareInputs`) is the corresponding
statement at the point `∞` of the projective line. Its proof in `InfinitySheafSwanProof` is the
model for the proof here.

## Auxiliary declarations

- `originLaurentHom k : K(A) → k((x))` (a definition) is `originFunctionFieldHom k` (module
  `OriginEndFieldComparison`) followed by the inclusion of the end field `endField k` into the
  Laurent series field.
- `denseRange_originLaurentHom`: `originLaurentHom k` has dense range. Its image contains the
  image of `RatFunc k` (`exists_originFunctionFieldHom_eq`), which is dense in `k((x))`
  (`LaurentSeries.coe_range_dense` of Mathlib).
- `valued_v_originLaurentHom_section`: let `W` be an affine open of `A` containing the origin
  `originPoint k` and `r` a section of `A` over `W`. Then the image `α(r)` of `r` under
  `α = originLaurentHom k` has valuation `≤ 1`. It has valuation `< 1` exactly when `r` lies in
  the prime ideal of the origin in `Γ(A, W)`. The image of the germ of `r` at the origin in the
  end ring `endRing k` is a power series (`originFunctionFieldHom_algebraMap`,
  `algebraMap_comp_subtype_endRing`, module `EndRingDvr`). Its valuation is `< 1` exactly when
  its constant coefficient vanishes (`valued_v_ofPowerSeries_lt_one_iff`, module
  `InfinityFunctionField`). By `mem_maximalIdeal_endRing_iff`, that holds exactly when the germ
  maps into the maximal ideal of the end ring. The map from the local ring at the origin to the
  end ring is a local homomorphism (`isUnit_map_iff`). The local ring at the origin is the
  localization of `Γ(A, W)` at the prime of the origin (`IsAffineOpen.isLocalization_stalk`).
- `specMap_comp_fromSpecStalk_genericPoint_origin`: let `W` be a nonempty open of `A` and `Q` a
  place. Let `ι₀` be an embedding of the decomposition field `K(A)_Q` into `k((x))` whose
  restriction to `K(A)` is `originLaurentHom k`. Then the point `Spec k((x)) → Spec K(A) → A`
  given by `ι₀|_{K(A)}` and the generic point equals `endCompletionMap k` (the spectrum of
  `endField k ⊆ k((x))`, module `CompletionLisse`), followed by `puncturedEndToGm k .zero` and
  the inclusion of `𝔾_m`. The ring map `ι₀|_{K(A)}` is `originFunctionFieldHom k` followed by
  `endField k ⊆ k((x))`, so `specMap_originFunctionFieldHom_comp_curveGenericPoint` applies.
- `ladicSwan_upperStar_originLaurentPoint`: let `m : Spec k((x)) → 𝔾_m` be equal to
  `endCompletionMap k ≫ puncturedEndToGm k .zero`. Then the Swan conductor of the field
  monodromy of `F.upperStar ℓ m` is the right side of the statement. By
  `endCompletionMonodromyEquiv` (module `CompletionLisse`) and `ladicSwan_eq_of_equiv`, the right
  side is the Swan conductor of the field monodromy of the pullback of
  `F.upperStar ℓ (puncturedEndToGm k .zero)` along `endCompletionMap k`. The pullback along a
  composite is isomorphic to the iterated pullback (`adicUpperStarComp` of weil-conjectures).
  The field monodromy functor (`fieldMonodromyFunctor`, module `FieldMonodromy`) turns this
  isomorphism into an equivalence of representations, and `ladicSwan_eq_of_equiv` concludes.

## Proof of `originLisseSwan`

The proof works with the affine line as `(fourierLine k).left`. This is `affineLine k` by
definition, and the curve lemmas below apply to `fourierLine k`, the affine line as a scheme
over `Spec k`.

1. **A place above `0`.** By `fourierPoint_zero`, `fourierPoint k 0` is `originPoint k`. It
   has finite residue field (`fourierLineFinitePoints`, module `FourierLineFinitePointsProof`).
   Choose an affine open `W ∋ 0` of `A` (`exists_isAffineOpen_mem_and_subset`). Since `A` is a
   smooth curve, `R = Γ(A, W)` is a Dedekind domain
   (`isDedekindDomain_of_smoothOfRelativeDimension_one`, module
   `PointCompletionChoiceExistence`), and its fraction field is `K(A)`
   (`functionField_isFractionRing_of_isAffineOpen`). The prime `p` of the origin in `R` is
   nonzero (`primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one`). It is maximal because the
   origin has finite residue field (`IsAffineOpen.isMaximal_primeIdealOf` of weil-conjectures).
   The map from `R` to its integral closure `B` in `K(A)^sep` is injective, because
   `R → K(A) → K(A)^sep` is. By lying over for the integral extension `B` of `R`
   (`Ideal.exists_ideal_over_maximal_of_isIntegral`), there is a maximal ideal `Q` of `B` with
   `Q ∩ R = p`.
2. **A completion datum at `Q` through the end field.** The embedding
   `originLaurentHom k : K(A) → k((x))` has dense range (`denseRange_originLaurentHom`). On `R`
   it has valuation `≤ 1`, with `< 1` exactly on `p` (`valued_v_originLaurentHom_section`).
   `exists_placeCompletion_of_embedding` (module `PlaceCompletionOfEmbedding`) gives a
   completion datum `D` at `Q` with residue field `k`, whose embedding `ι₀ : K(A)_Q → k((x))`
   restricts to `originLaurentHom k` on `K(A)`. With `W` and `Q`, this gives a
   `PointCompletionChoice` `c` at the origin.
3. **The left side as a completion Swan conductor.** Apply the theorem `localTermsStatement`
   (module `LocalTermsProof`) to the affine line. Its last clause, for the lisse sheaf `F` on
   `𝔾_m` and the origin, which has finite residue field, gives
   `lissePointSwan A ℓ 𝔾_m F 0 = completionSwan 𝔾_m ℓ F D` for the choice `c`.
4. **The Laurent series point.** By `completionSwan_eq_ladicSwan_laurentPoint` (module
   `CompletionSwanLaurent`), this equals the Swan conductor of the field monodromy of the
   pullback of `F` to the point `D.laurentPoint 𝔾_m : Spec k((x)) → 𝔾_m`. That point followed
   by the inclusion of `𝔾_m` is the spectrum of `ι₀|_{K(A)}` followed by the generic point
   (`PlaceCompletionDatum.laurentPoint_ι`). By
   `specMap_comp_fromSpecStalk_genericPoint_origin`, it is therefore
   `endCompletionMap k ≫ puncturedEndToGm k .zero` followed by the inclusion of `𝔾_m`. The
   inclusion is a monomorphism, so `D.laurentPoint 𝔾_m = endCompletionMap k ≫
   puncturedEndToGm k .zero`.
5. **Conclusion.** `ladicSwan_upperStar_originLaurentPoint` applies to
   `m = D.laurentPoint 𝔾_m` and gives the right side.

The route differs from Laumon's text only in bookkeeping. The Library's `lissePointSwan` is
defined with a choice of affine neighbourhood, place and completion datum. `LocalTermsStatement`
lets the proof pick the completion datum. It picks one that extends the completion of the end
field at `0`, so that both sides become the monodromy of pullbacks of `F` to the same point
`Spec k((x)) → 𝔾_m`.

## Axioms

`originLisseSwan` is a theorem at universe `u`. It depends only on `propext`,
`Classical.choice` and `Quot.sound`.
