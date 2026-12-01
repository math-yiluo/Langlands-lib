# Coefficient conjugation of integral sections: generic value and reduction

## Setting

`R` is a domain with fraction field `K`, `G` is a group scheme over
`Spec K` and `M : IntegralModel R K G`. `A` is a domain with fraction field
`L`, with algebra maps `R → A → L` and `R → K → L` forming scalar towers.
`M.baseChange A L` is the integral model of the base change
`baseChanged K L G` obtained from `M` by extending the coefficients along
`R → A`; its group scheme is the pullback of `M.group` along
`Spec A → Spec R`. For the statements about reduction, `R` and `A` are
moreover local and `R → A` is a local homomorphism; `k` and `κ` denote the
residue fields of `R` and `A`.

## Definitions

- `coefficientConjugateSection α s`, for an `R`-algebra automorphism
  `α : A ≃ₐ[R] A` and an integral section `s` of `M.baseChange A L`.
  `baseChangeSectionsEquiv` identifies `s` with an `A`-valued point of the
  original group scheme `M.group` over `R`. Changing the coefficients of
  that point along `α` (`changeRing`, which precomposes it with
  `Spec α`) and translating back gives the conjugate section. No locality
  is needed.
- `residueBaseChangePoint s`, for an integral section `s` of
  `M.baseChange A L`. It is the reduction `(M.baseChange A L).reduction s`,
  a rational point of the special fibre of the extended model, transported
  by the inverse of `specialFibreBaseChangeIso` to a rational point of
  `baseChanged k κ M.specialFibre`, the extension to `κ` of the special
  fibre of `M`.

## Results

- `specialFibreBaseChangeIso_fst_fst`. The isomorphism
  `specialFibreBaseChangeIso`, followed by the two pullback projections
  from the special fibre of `M.baseChange A L` to `M.baseChange A L` and
  then to `M.group`, equals the two projections from
  `baseChanged k κ M.specialFibre` to `M.specialFibre` and then to
  `M.group`.
- `residueBaseChangePoint_fst`. The `κ`-point of `M.specialFibre` that
  corresponds to `residueBaseChangePoint s` under `baseChangeCoeffEquiv`,
  projected to `M.group`, is the `A`-point
  `baseChangeSectionsEquiv s` restricted along `Spec κ → Spec A`. In
  other words, reduction of an extended section is computed through the
  original special fibre.
- `residueBaseChangePoint_coefficientConjugateSection`. Let `β` be the
  residue-field automorphism `IsLocalRing.ResidueField.mapAlgEquiv' α`
  of `κ` over `k`. Then the reduction of
  `coefficientConjugateSection α s` is `rationalConjugate k κ
  M.specialFibre β` applied to the reduction of `s`.
- `integralPointMap_coefficientConjugateSection`. Let `σ` be an
  automorphism of `L` over `K` with `ι ∘ α = σ ∘ ι` for
  `ι = algebraMap A L`. Then the generic value
  `(M.baseChange A L).integralPointMap` of
  `coefficientConjugateSection α s` is `rationalConjugate K L G σ`
  applied to the generic value of `s`. No locality is assumed.

## Proofs

`specialFibreBaseChangeIso` is built from the coefficient square
`residueCoefficientSquare`: both composites `Spec κ → Spec k → Spec R`
and `Spec κ → Spec A → Spec R` agree. It is the inverse of the
composition isomorphism `baseChangeCompIso` for the first composite, then
an `eqToIso` along the equality of the two composites, then
`baseChangeCompIso` for the second. The private lemma
`coefficientSquare_fst_fst` proves the projection identity for any such
composite of isomorphisms, from `baseChangeCompIso_inv_fst` and the
identity of `eqToIso` on the projection from a pullback along equal maps.
`specialFibreBaseChangeIso_fst_fst` is this lemma for the residue
square.

`residueBaseChangePoint_fst` composes
`specialFibreBaseChangeIso_fst_fst` with the inverse isomorphism. The
reduction of `s` is the base change of `s` along `residueBaseMap A`, and
`baseChangeSectionHom_fst` computes its projection.

For `residueBaseChangePoint_coefficientConjugateSection`, write
`x` for the reduction of the conjugate section and `y` for the
`β`-conjugate of the reduction of `s`. A point of a pullback over `Spec κ`
is determined by its projection to `M.group` (private lemma
`point_ext_pullback`), and `baseChangeCoeffEquiv` is injective. It
therefore suffices to compare the projections of `x` and `y` to
`M.group`. By `residueBaseChangePoint_fst` the projection of `x` is the
`A`-point of the conjugate section, which is `Spec α` followed by the
`A`-point of `s`, restricted to `Spec κ`. The private lemma
`residueBaseMap_automorphism` records that the reduction map
`Spec κ → Spec A` intertwines `Spec α` with `Spec β`, from
`IsLocalRing.ResidueField.mapAlgEquiv'_residue`. By
`baseChangeCoeffEquiv_rationalConjugate` the projection of `y` is
`Spec β` followed by the projection of the reduction of `s`. The two
agree by a second use of `residueBaseChangePoint_fst`.

For `integralPointMap_coefficientConjugateSection`, the injective
`baseChangeCoeffEquiv K L G` converts `rationalConjugate` into the action
`Lie.affineMap G σ` on `L`-points of `G`. The injective
`M.genericModelPointEquiv L` then converts `L`-points of `G` into
`L`-points of `M.group`, and `genericModelPointEquiv_coefficientPointMap`
identifies the generic value of an extended section with its `A`-point
`s₀` precomposed with `Spec ι : Spec L → Spec A`. On the left side, the
`A`-point of the conjugate section is `s₀ ∘ Spec α`, and its generic value
is `s₀ ∘ Spec α ∘ Spec ι`: the `A`-point is precomposed first with
`Spec α` and then with `Spec ι`. On the right side, the `σ`-conjugate of
the generic value of `s` is `s₀ ∘ Spec ι ∘ Spec σ`: first `Spec ι`, then
`Spec σ`. The two agree because `Spec α ∘ Spec ι = Spec ι ∘ Spec σ` as
morphisms `Spec L → Spec A`. By contravariance of `Spec` this is the image
of the hypothesis `ι ∘ α = σ ∘ ι`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

- Proposition A.5.19(3), printed p. 642 (PDF p. 673). For integers
  `2n ≥ m ≥ n > 0` and a flat coefficient algebra it gives an injective
  group homomorphism (A.5.1) from a congruence quotient of the group to
  the corresponding quotient of Lie-algebra lattices. The homomorphism is
  surjective when the coefficient ring is local Henselian, and it is
  functorial in the group and in the coefficient ring.
- Theorem 13.5.1(1), printed p. 474 (PDF p. 505), asserts that the
  resulting Moy–Prasad isomorphism is compatible with unramified
  algebraic extensions.
- Proposition B.10.17, printed p. 695 (PDF p. 726), uses a
  Galois-equivariant identification between the points of a vector group
  over the residue field and the points of its Lie algebra.

The two comparisons in this module are point-level inputs to such
equivariance arguments, not statements of the source. A coefficient
automorphism `α`, with field companion `σ`, is applied to an integral
point of a base-changed model. The result has the `σ`-conjugate generic
point and the `β`-conjugate reduction. Both facts follow from
functoriality of base change of points.
