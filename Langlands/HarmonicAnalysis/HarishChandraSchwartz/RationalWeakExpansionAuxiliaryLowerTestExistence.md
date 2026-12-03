# Lower test sections with a prescribed value

In the proof of Proposition V.1.1 (4) of Waldspurger, *La formule de Plancherel pour les
groupes p-adiques d'après Harish-Chandra* (2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`, printed p. 292 (one-based
PDF p. 58), Waldspurger chooses a dual section supported in `P'(Ū' ∩ K)` whose image under the
opposite intertwiner has nonzero value at `1`. In `RationalWeakExpansionAuxiliaryPositivePairing` the
Library uses a section `t` of the compact picture of `Ind_{P(χ_s)}^{L}(B^∨ ∘ e_s⁻¹)` at `K'`.
Its value on `Q' = K' ∩ ι⁻¹(Q)` is the functional `x̌` transported by `dualConjugateLinearEquiv`.
It vanishes off `(P(χ_s) ∩ K') Q'`. This module constructs the section using that `x̌` is fixed
by the Levi projections of the points of `P(ψ₊) ∩ Q`.

## Notation

As in `RationalWeakExpansionFactorBaseChange` and `RationalWeakExpansionLowerTestSection`:
`B` is a smooth complex representation of the Levi points `M_I(F)`; `n` is a normalizer point
with `n M_I n⁻¹ ⊆ M_{I'}`; `ψ₊` is the auxiliary cocharacter of `(ζ', n)` and `χ_s` the lower
cocharacter of the lower ambient group `L = M_{I'}`. The map `ι : L(F) → G(F)` includes the
points (`lowerPointHom`). The map `e_s` is the forward conjugation from `M_I(F)` to the Levi of
`χ_s` (`lowerLeviConjugation`). Write `ⁿB` for the conjugate of `B` on the Levi of `ψ₊`
(`conjugateRep`), `Č₊[B]` for its smooth dual and `A_L` for the pullback of `B^∨` along
`e_s⁻¹`. The map `dualConjugateLinearEquiv … B` transports the functional `x̌` on `ⁿB` by
retaining its underlying functional on `B`, giving the vector `x̌_L` of the lower coefficients.

## A generic projection lemma

`Langlands.Plancherel.projection_map_of_le`: let `P = M ⋉ U` in `G` and `P_L = M_L ⋉ U_L` in
`L` be semidirect decompositions and `e : L → G` a homomorphism mapping `P_L`, `M_L`, `U_L`
into `P`, `M`, `U`. Then for `p ∈ P_L` the `M`-component of `e(p)` is `e` of the `M_L`-component
of `p`.

Proof: write `p = m u` with `m ∈ M_L`, `u ∈ U_L`. Then `e(m)⁻¹ e(p) = e(u) ∈ U` and
`e(m) ∈ M`, so `e(m)` is the `M`-component of `e(p)` (`projection_eq_iff`).

## Statements on the lower Levi

- `lowerPointHom_mem_auxiliaryLevi`, `lowerPointHom_mem_auxiliaryRadical`: `ι` maps the Levi
  and the radical of `χ_s` into the Levi and the radical of `ψ₊`. Both are read from the
  realization of the Levi and radical of `χ_s` inside those of `ψ₊`
  (`auxiliary_realization`, through `RealizedLeviTransport.centralizer_mem` and
  `RealizedLeviTransport.unipotent_mem`).
- `auxiliaryProjection_lowerPointHom`: for `p ∈ P(χ_s)`, the Levi projection of `ι(p)` in
  `P(ψ₊)` is `ι` of the Levi projection of `p` in `P(χ_s)`. This is `projection_map_of_le`
  with the two statements above and `lowerPointHom_mem_of_mem_lowerParabolic`.
- `pullback_contragredient_dualConjugate`: for `m` in the Levi of `χ_s` with `ι(m)` in the
  Levi of `ψ₊`, the action of `A_L` at `m` on `x̌_L` is the transport by
  `dualConjugateLinearEquiv … B` of the action of `Č₊[B]` at `ι(m)` on `x̌`. Both evaluate `x̌` at
  `B((n⁻¹ ι(m) n)⁻¹) v`: the point `e_s⁻¹(m)` is the conjugate `n⁻¹ ι(m) n`, which is the image
  of `ι(m)` under the conjugation that defines `ⁿB`.
- `dualConjugate_fixed_lowerTest`: let `Q` be an open subgroup of `G(F)` and `x̌ ∈ Č₊[B]` fixed
  by the Levi projections of the points of `P(ψ₊) ∩ Q`. Then for every `p ∈ P(χ_s) ∩ K'` with
  `ι(p) ∈ Q`, the inducing action of the lower compact picture at `p`, namely the action of
  `A_L` at the Levi projection of `p`, fixes `x̌_L`.

  Proof: `ι(p) ∈ P(ψ₊) ∩ Q`, so `x̌` is fixed by the Levi projection of `ι(p)`, which is `ι`
  of the Levi projection of `p` (`auxiliaryProjection_lowerPointHom`). Conclude with
  `pullback_contragredient_dualConjugate`.
- `exists_lowerTestSection`: under the hypotheses of `dualConjugate_fixed_lowerTest`, for every
  open subgroup `K'` of `L(F)`, the compact picture for `A_L` at level `K'` has a section `t`
  with `t(q) = x̌_L` for every `q ∈ Q'` and `t(k) = 0`
  for every `k ∈ K'` outside `(P(χ_s) ∩ K') Q'` (`compactTestSupport`).

  Proof: `Q'` is open in `K'` (`isOpen_lowerTestSubgroup`, `ι` is continuous), and `x̌_L` is fixed
  by the inducing action of `P(χ_s) ∩ Q'` (`dualConjugate_fixed_lowerTest`). Use
  `compactTestSection` (module `CompactPictureNondegeneracy`) with value `x̌_L`. The lemmas
  `compactTestSection_eval_of_mem` and `compactTestSection_eval_eq_zero` give its evaluations.
