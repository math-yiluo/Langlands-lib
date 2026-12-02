# The action of `P_{x,0}` on the Moy–Prasad Lie and dual graded pieces

`moyPrasadLieGradedAction` proves `MoyPrasadLieGradedActionStatement`. This is
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.3.4 (p. 471)
together with Proposition 13.2.5(2) (p. 469), for the constructed filtration
`L = P.lieFiltrationData hZ hU hOrder hP`. The models `𝒢_{x,r}` are chosen with
`moyPrasadModel`. Periodicity `𝔤_{x,r+1} = 𝔪 𝔤_{x,r}` and `L.IsPeriodic` come
from `moyPrasadLiePeriodic`. `moyPrasadLieSpan` identifies `L.lieFiltration x r`
with the model lattice `𝔤_{x,r}`. The theorem is
`moyPrasadLieGradedAction_of_periodic` applied to `moyPrasadLiePeriodic`.

## Points and models

`moyPrasadModel_congruenceSubgroupAt_one` identifies the first congruence
subgroup of `𝒢_{x,r}(𝒪)` with `P_{x,r+1}`, using
`congruenceSubgroupAt_eq_integralPoints_of_lift`.
`minimalCongruentMoyPrasad_eq_comap_model` writes `P_{x,r}` as the preimage of
the point group over the maximal unramified extension `K`. Two consequences
follow:

* `moyPrasadModelConjugation`: for `g ∈ P_{x,0}`, conjugation by `g` extends to
  an endomorphism of `𝒢_{x,r}`. The proof applies `unramifiedSmoothHomExtension`
  (Corollary 2.10.10, p. 124) with the normality of the upstairs point groups
  in the depth-zero group.
* `minimalCongruentMoyPrasad_commutator_mem`: the commutator bound
  `[P_{x,a}, P_{x,b}] ⊆ P_{x,a+b}` (Proposition 13.2.5(4)) descends from `K`.

## Stability and normality

`GenericLie.map_innerIso` identifies the differential of inner conjugation
with `GenericLie.adjoint`. Hence `adjoint_mem_moyPrasadLie` holds: `Ad(g)`
preserves `𝔤_{x,r}` for `g ∈ P_{x,0}`. Applied to `g` and `g⁻¹`, this gives
`minimalCongruentMoyPrasad_le_filtrationStabilizer`.

`mem_minimalCongruentMoyPrasadPlus` describes `P_{x,0+}` as the directed union
of the `P_{x,s}`, `s > 0`. Let `g ∈ P_{x,0}` and `n ∈ P_{x,s}`. Then
`g n g⁻¹ = [g, n] n`, and the commutator bound puts this element in `P_{x,s}`.
This proves `minimalCongruentMoyPrasadPlus_normal`.

## Positive depth gain

`adjoint_sub_mem_moyPrasadLie` assumes `𝔤_{x,t+1} = 𝔪 𝔤_{x,t}`, `s ≤ 1` and
`n ∈ P_{x,s}`. It shows `Ad(n) X - X ∈ 𝔤_{x,t+s}` for `X ∈ 𝔤_{x,t}`. The proof
applies `IntegralModel.map_sub_mem_lieLattice_of_congruence` with
`M = 𝒢_{x,t}`, `N = 𝒢_{x,t+s}` and the following inputs:

* the conjugation `M → M` by `n`;
* the comparison `N → M` of `moyPrasadModelHom`;
* for `g` in the first congruence subgroup `P_{x,t+1}` of `M`, the commutator
  `n g n⁻¹ g⁻¹ ∈ P_{x,t+s+1}`, which is the first congruence subgroup of `N`;
* `𝔪 𝔤_{x,t} = 𝔤_{x,t+1} ⊆ 𝔤_{x,t+s}`, by periodicity and
  `moyPrasadLie_antitone`.

`exists_hasDepthGain` gives each `n ∈ P_{x,0+}` a gain `min s 1` on
`L.lieFiltration`, where `n ∈ P_{x,s}` with `s > 0`.

## Graded pieces

`actsTriviallyOnGraded_of_hasDepthGain` and
`actsTriviallyOnDualGraded_of_hasDepthGain` from `KPLieFiltrationDepthGain`
turn these gains into trivial actions of `P_{x,0+}` on `𝔤_{x,r}/𝔤_{x,r+}` and
on `𝔤*_{x,r}/𝔤*_{x,r+}` for every real `r`. The dual case is by evaluation,
`(Ad*(n) X - X)(Y) = X(Ad(n⁻¹) Y - Y)`.

In KP the action on graded pieces comes from the action of the group scheme
`𝒢⁰_x` on `𝒢_{x,r}` and on its Lie algebra. The proof here works with
rational points and congruence–Lie classes (Proposition A.5.19(3), p. 642)
instead. The sources are registered as
`kaletha-prasad-2023-bruhat-tits-new-approach` and
`kaletha-prasad-2024-corrections`.
