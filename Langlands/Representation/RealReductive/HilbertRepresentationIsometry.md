# Hilbert representations related by isometries

Module `Langlands.Representation.RealReductive.HilbertRepresentationIsometry`.

This module collects elementary facts about continuous representations on complex inner
product spaces, `π : G →* (V →L[ℂ] V)`. They are used to move a representation from one
Hilbert realization to another, for example between universes or between a representation
and an isometric copy of it. It also proves two facts about the parabolic pairs of a real
reductive group.

## Transfer along isometries

Let `e : V ≃ₗᵢ[ℂ] W` be a linear isometric equivalence with `e (π g x) = π' g (e x)` for all
`g` and `x`.

- `HasTraceOn.of_linearIsometryEquiv` and `hasTraceOn_iff_of_linearIsometryEquiv`: for a
  subgroup `H`, a measure `μ` on `H` and a function `f`, `π` has trace `c` on `(H, μ, f)` exactly
  when `π'` does. The operator for `π'` is the conjugate `e ∘ T ∘ e⁻¹`
  (`Langlands.Analysis.OperatorIdeals.isometryConj`). It is trace class with the same trace by
  `isTraceClass_isometryConj` and `operatorTrace_isometryConj`. The weak integrals are carried
  over by `LinearIsometryEquiv.integrable_comp_iff` and `LinearIsometry.integral_comp_comm`.
- `IsTopologicallyIrreducible.of_linearIsometryEquiv`: topological irreducibility passes from
  `π` to `π'`. The proof pulls a closed invariant subspace back along `e`.
- `isAdmissible_of_linearIsometry`: if `e : V →ₗᵢ[ℂ] W` is only an equivariant isometric
  embedding and `π'` is admissible for a subgroup `K`
  (`Langlands.Archimedean.IsAdmissible`), then so is `π`. Composition with `e` embeds each space
  of `K`-intertwiners `intertwiners π K d τ` injectively into `intertwiners π' K d τ`, which is
  finite-dimensional.
- `smul_of_injective_intertwining`: if `π' g` acts by the scalar `c` and `e` is injective and
  equivariant, then `π g` acts by `c`. This carries central characters back along embeddings.
- `symm_intertwining_of_linearIsometryEquiv`: the inverse `e.symm` is again equivariant,
  `e.symm (π' g y) = π g (e.symm y)`.
- `mem_kFiniteVectors_of_intertwining`: an equivariant linear map `e : V →ₗ[ℂ] W` sends
  `K`-finite vectors of `π` to `K`-finite vectors of `π'` (`kFiniteVectors`). The span of the
  `K`-orbit of `e x` is the image under `e` of the span of the `K`-orbit of `x`, so it is
  finite-dimensional when that span is.

## Two elementary facts

- `hasTraceOn_zero_of_subsingleton`: on the zero space every function has trace `0` on every
  subgroup, with the zero operator.
- `continuous_of_centralScalar`: if a continuous representation `π` on a nonzero space acts
  through a character `ω : Z(G) →* ℂˣ` of the centre, `π z x = ω(z) x`, then `ω` is
  continuous. For a fixed `x ≠ 0`, `ω(z) = ⟪x, π(z) x⟫ / ⟪x, x⟫` is continuous in `z`, and so is
  `ω(z)⁻¹ = ω(z⁻¹)`; a map into `ℂˣ` is continuous when both are (`Units.continuous_iff`).

## Traces against a mismatched central scalar

`HasTraceOn.eq_zero_of_covariant`: let `H` be a subgroup of a topological group with a
left-invariant measure `μ`. Let `z ∈ H` act by the scalar `b` and let `f(z g) = a f(g)` for
`g ∈ H`. If `π` has trace `c` on `(H, μ, f)` and `a b ≠ 1`, then `c = 0`. The integrated
operator is `T x = ∫_H f(g) π(g) x dμ(g)`. Substituting `g ↦ z g`, which preserves `μ`
(`integral_mul_left_eq_self`), gives `T x = ∫ a f(g) b π(g) x dμ = a b T x`. Hence `T = 0` and
`c = operatorTrace 0 = 0`. For a test function covariant under a central character, the trace
on `H` therefore vanishes when the covariance character and the inverse of the
representation's central character differ at some `z` in `Z(G) ∩ H`. A mismatch only outside
`H` is not enough. For example, take `G = ℂˣ`, `H = U(1)` with probability Haar measure,
`f = 1` and the one-dimensional representation `π(z) = |z|`. The central character of `π` is
not trivial on `G`. It is trivial on `H`, however, so the integrated operator on `H` is the
identity and the trace is `1`.

## Separability

`separableSpace_of_isTopologicallyIrreducible`: a topologically irreducible continuous
representation of a separable topological group lives on a separable space. Take a nonzero
vector `x`. The closed linear span of its orbit `{π g x}` is closed and invariant, and it
contains `x`, so by irreducibility it is the whole space. The orbit is the continuous image of
the separable group `G`, so its closed span is separable.

## Temperedness and the choice of Haar measure

`IsTempered.of_isHaarMeasure` and `isTempered_iff_of_isHaarMeasure`: for a linear real
reductive group `R`, `IsTempered R π μ` does not depend on the Haar measure `μ` of `⁰G`.
`⁰G` is locally compact and second countable (`locallyCompactSpace_zeroGroup`,
`secondCountableTopology_zeroGroup`). So two Haar measures differ by a finite scalar
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`), and `L^p` membership of the coefficients
is unchanged by it (`MemLp.smul_measure_nnreal`). The unitarity condition does not involve the
measure. The Haar instances of these two lemmas, and the left-invariance instance of
`HasTraceOn.eq_zero_of_covariant`, carry the names `hμ` and `hμ'`, so that a caller can pass
an instance by name when its type matches the required one only up to unfolding definitions.

`IsTempered.of_linearIsometryEquiv`: temperedness passes along an equivariant linear isometric
equivalence `e` of Hilbert representations of `G`. Unitarity on `⁰G` holds because `e` preserves
inner products. For `K`-finite vectors `v, w` of the target, `e.symm v` and `e.symm w` are
`K`-finite (`mem_kFiniteVectors_of_intertwining` for the equivariant inverse), and the
coefficient `g ↦ ⟪v, π'(g) w⟫` equals `g ↦ ⟪e.symm v, π(g) (e.symm w)⟫`, which lies in the
required `L^p` spaces.

## The zero group of `⁰M`

Let `P` be a parabolic pair of a real reductive group, with `M = P.zeroLeviSubgroup` (the
group `⁰M` of the Langlands decomposition `P = ⁰M A N`) and its real reductive structure
`P.zeroLevi`.

- `ParabolicPair.zeroLevi_zeroGroup_eq_top`: the zero group of `P.zeroLevi` is all of `M`.
  The zero group (`RealReductiveGroup.zeroGroup`) of `M` consists of the `m` with
  `χ m ^ 2 = 1` for every continuous homomorphism `χ : M →* ℝˣ`. The group `M` itself consists
  of the elements `g` of the Levi subgroup `L = P.leviSubgroup` with `χ g ^ 2 = 1` for every
  continuous `χ : L →* ℝˣ`. Given `χ` on `M`, compose it with the continuous projection
  `P.zeroLeviPart : L →* M`. This gives a continuous homomorphism on `L`, so its square is
  trivial at every `m` in `M`. The projection is the identity on `M`: the split coordinate of an
  element of `M` is `0`, so its split part `exp 0` is `1`. Hence `χ m ^ 2 = 1`.
- `ParabolicPair.IsBasicData.isIrreducible` and `ParabolicPair.IsBasicData.isUnitary`: the
  representation `δ` of basic data `(δ, ν)` (`ParabolicPair.IsBasicData`) is topologically
  irreducible and unitary on `M`. In the discrete-series case, the definition gives
  unitarity on the zero group of `P.zeroLevi`, which is `M` by the previous item. In the
  limit-of-discrete-series case, the definition gives unitarity on `M` directly.

These facts are standard. The unitarity of the inducing data of basic representations is part
of the setting of Clozel and Delorme (*Le théorème de Paley-Wiener invariant pour les groupes
de Lie réductifs II*, Ann. Sci. ÉNS 23 (1990), §1.3). The module proves each fact from the
Library's definitions.
