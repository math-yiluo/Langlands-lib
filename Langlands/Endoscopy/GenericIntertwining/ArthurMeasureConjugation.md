# Arthur's measures under conjugation

Let `G` be a topological group of invertible `D × D` matrices over a field `L`, `F` a subfield
(`Algebra F L`) with a measurable structure in which multiplication is measurable
(`[MeasurableMul F]`, so multiplication by a fixed field element is measurable) and a
σ-finite measure `μF`, and `X : ι → Matrix (Fin D) (Fin D) L` a finite
family of root vectors with factors `c : ι → [0, ∞]`. For parabolic decompositions `Q, Q'` of a
Levi subgroup, `arthurMeasure μF X c Q Q'` is the measure on
`WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}` obtained as
`(∏_{q ∈ movingRoots} c q) • (μF^{movingRoots}).map (t ↦ cosetOf (expMat (∑_q t_q X_q)))`.
Here `expMat A = ∑_{k < D} A^k / k!` is the truncated exponential, and
`movingRoots F X Q.N Q'.N` is the set of root indices `q` such that `expMat (t X_q)` is the
matrix of an element of `N_{Q'}` for every `t ∈ F` but not of an element of `N_Q` for every
`t ∈ F`. The module proves that conjugation by a Weyl lift carries this measure for
one pair to the same construction for the conjugate pair.

## Main result

`arthurMeasure_lintegral_conj μF X c x σ ε hε0 hε hc hX h h' Φ Φ' hf hΦ`. Let `x : Lift P P'`
have representative `x̃` with matrix `W`, and suppose:

- `σ : ι ≃ ι` and `ε : ι → F` with `ε_q ≠ 0` and `W X_q W⁻¹ = ε_q X_{σ q}` for all `q` (`hX`);
- multiplication by each `ε_q` preserves `μF` (`hε`), and `c (σ q) = c q` (`hc`);
- `x` carries `Q, Q'` to `R, R'` (`h : x.Transports Q R`, `h' : x.Transports Q' R'`);
- the map `t ↦ cosetOf (expMat (∑_q t_q X_q))` is almost everywhere measurable for
  `μF^{movingRoots}` and the Borel σ-algebra of the quotient (`hf`).

Let `Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}`, with values in
`[0, ∞]`, satisfy `Φ(y) = Φ'(x̃ y x̃⁻¹)` (`hΦ`). Then
`∫⁻ Φ d(arthurMeasure μF X c Q Q') = ∫⁻ Φ' d(arthurMeasure μF X c R R')`.

## Auxiliary results

In the namespace `ArthurMeasure`:

- `map_comp_measurableEquiv e g μ`: `μ.map (g ∘ e) = (μ.map e).map g` for a measurable
  equivalence `e` and an arbitrary map `g`. If `g` is not almost everywhere measurable for
  `μ.map e`, then neither is `g ∘ e` for `μ`, and both sides are `0`.
- `measurable_dite_choose hι hA hg d`: for a measurable embedding `ι` and measurable maps `A`
  and `g`, the map `t ↦ g a` if `A t = ι a`, and `t ↦ d` if `A t ∉ range ι`, is measurable. It
  is the piecewise map of a measurable extension of `g` along `ι`
  (`MeasurableEmbedding.exists_measurable_extend`) on the measurable set `A⁻¹(range ι)`. This
  is the shape of `cosetOf`.
- `expMat_conj W A`: `expMat (W A W⁻¹) = W (expMat A) W⁻¹`, since the truncated exponential
  is a linear combination of powers and `(W A W⁻¹)^k = W A^k W⁻¹`.
- `matrixIn_conj g h A`: if conjugation by `g` carries `N` onto `N₁`, then `A` is the matrix of
  an element of `N` if and only if `W A W⁻¹` is the matrix of an element of `N₁`.
- `mem_movingRoots_conj`: under `hX`, and when conjugation by `g` carries `N, N'` onto `N₁, N₁'`,
  `q ∈ movingRoots F X N N' ↔ σ q ∈ movingRoots F X N₁ N₁'`. Indeed
  `W exp(t X_q) W⁻¹ = exp(t ε_q X_{σ q})`, and `t ↦ t ε_q` is a bijection of `F`.
- `cosetOf_conj g hN' T hT A`: if `T` sends the class of `y ∈ N'` to the class of `g y g⁻¹`,
  then `T (cosetOf A) = cosetOf (W A W⁻¹)`. This covers both the case where `A` is the matrix of
  an element of `N'` and the case where it is not, in which both sides are the base point.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, where the measures on the unipotent
radicals are fixed through Chevalley root vectors so that the intertwining operators are
compatible with conjugation by Weyl representatives. The statement here is the change of
variables `y ↦ x̃ y x̃⁻¹` in Arthur's measure.

## Proof of `arthurMeasure_lintegral_conj`

Conjugation by `x̃` restricts to a topological isomorphism `e : N_{Q'} → N_{R'}`
(`subgroupEquiv` of `Continuous.innerConjugationEquiv`, using `h'.radical`) that carries
`N_Q ∩ N_{Q'}` onto `N_R ∩ N_{R'}` (by `h.radical`). Hence it descends to a homeomorphism
`T : (N_Q ∩ N_{Q'}) \ N_{Q'} ≃ₜ (N_R ∩ N_{R'}) \ N_{R'}`
(`QuotientIntegration.leftQuotientHomeomorphOfOpenHom`) with `T(N y) = N(x̃ y x̃⁻¹)`. Both
quotients carry their Borel σ-algebras.

By `mem_movingRoots_conj`, `σ` restricts to a bijection `eM` of the moving roots. Let
`π : F^{movingRoots(Q,Q')} → F^{movingRoots(R,R')}` multiply the `q`-th coordinate by `ε_q` and
move it to place `eM q`. It is a measurable equivalence (each coordinate map `t ↦ ε_q t` and
its inverse are measurable by `[MeasurableMul F]`) that preserves the product measures
(`measurePreserving_pi` with `hε`, then `measurePreserving_piCongrLeft`). By `cosetOf_conj`,
`expMat_conj` and `hX`,
`T (cosetOf (expMat (∑_q t_q X_q))) = cosetOf (expMat (∑_r (π t)_r X_r))`.
So the image under `T` of the pushforward of `μF^{movingRoots(Q,Q')}` is the pushforward of
`μF^{movingRoots(R,R')}`. This uses `hf` to compose the image measures
(`AEMeasurable.map_map_of_aemeasurable`), then `map_comp_measurableEquiv` for `π` and
`MeasurePreserving.map_eq`. The scalar factors agree because `eM` reindexes the product of the
`c q` and `c (σ q) = c q`. Hence `T` maps `arthurMeasure μF X c Q Q'` to
`arthurMeasure μF X c R R'`. Finally `lintegral_map_equiv` and `Φ' ∘ T = Φ` (from `hΦ` on
representatives) give the equality of the integrals.
