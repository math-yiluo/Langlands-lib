# Specialization chains from prime chains in local rings of a scheme

This module translates chains of prime ideals in the local ring `𝒪_{X,x}` of a scheme into
chains of points of `X`, through Mathlib's morphism `X.fromSpecStalk x : Spec 𝒪_{X,x} ⟶ X`.
It proves that a local ring of Krull dimension at least `m` gives a strict chain of `m + 1`
generizations of `x`, and a form of Krull's principal ideal theorem for such chains. It
contains no `sorry` and no new axioms.

## Mathematical content

Write `x ⤳ y` when `y` lies in the closure of `x` (`x` is a generization of `y`). The morphism
`Spec 𝒪_{X,x} ⟶ X` is an embedding whose image is the set of generizations of `x`
(`Scheme.range_fromSpecStalk`); it sends the closed point to `x` and a prime `𝔮` with
`𝔮 ⊆ 𝔮'` to a generization of the image of `𝔮'`.

**Basic opens.** For a global section `f` of `X`, the point of `X` given by a prime `𝔮` of
`𝒪_{X,x}` lies in the basic open set `X_f` if and only if the germ `f_x` is not in `𝔮`.

**Chains from dimension.** If `dim 𝒪_{X,x} ≥ m`, there is a chain `𝔮_0 ⊊ ⋯ ⊊ 𝔮_m = 𝔪_x`
of primes ending at the maximal ideal (the height of the maximal ideal is the Krull dimension
of a local ring). Its image is a chain `x = c 0, c 1, …, c m` of points of `X` with
`c (i + 1) ⤳ c i`, and the points are distinct because the map is injective.

**Principal ideal theorem.** Let the local ring at `z` be Noetherian, let `f` be a global
section with `z ∉ X_f`, and let `z = c 0, c 1, …, c (m + 1)` be a strict chain of
generizations. Then there is a strict chain `z = y 0, y 1, …, y m` of generizations of `z`
whose points all lie outside `X_f` and are all specializations of `c (m + 1)`. In
commutative algebra: given a chain of primes `𝔭_0 ⊊ ⋯ ⊊ 𝔭_{m+1} = 𝔪` in the Noetherian local
ring `𝒪_{X,z}` and `x = f_z ∈ 𝔪`, there is a chain `𝔮_0 ⊊ ⋯ ⊊ 𝔮_{m+1}` with the same ends
`𝔮_0 = 𝔭_0`, `𝔮_{m+1} = 𝔪`, and with `x ∈ 𝔮_1`. This is Mathlib's
`PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last`, a consequence of Krull's height theorem.
The primes `𝔮_1, …, 𝔮_{m+1}` contain `f_z` and contain `𝔭_0`; their images in `X` are the
`y i`.

The facts are standard (the correspondence between the local ring at a point and the
generizations of the point, and Krull's principal ideal theorem); this module packages them in
the form used in `NeronIsogenyFactorImageDimensionProof`, where `f` is a uniformizer of a
discrete valuation ring pulled back to a scheme over it, so that `X_f` is the generic fibre
and its complement is the special fibre.

## Declarations

Namespace `Langlands.AlgebraicGeometry.SpecializationChain`; `X` is a scheme.

- `fromSpecStalk_mem_basicOpen_iff x f q`: for `f : Γ(X, ⊤)` and
  `q : PrimeSpectrum (X.presheaf.stalk x)`,
  `X.fromSpecStalk x q ∈ X.basicOpen f ↔ X.presheaf.germ ⊤ x trivial f ∉ q.asIdeal`.
- `exists_chain_of_le_ringKrullDim_stalk x h`: from
  `(m : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x)`, a map `c : Fin (m + 1) → X` with
  `c 0 = x`, `c i.succ ⤳ c i.castSucc` and `c i.succ ≠ c i.castSucc` for all `i : Fin m`.
- `exists_chain_in_zeroLocus z f hz c hc0 hspec hne`: for `z` with
  `[IsNoetherianRing (X.presheaf.stalk z)]`, `f : Γ(X, ⊤)` with `z ∉ X.basicOpen f`, and a strict
  chain `c : Fin (m + 2) → X` of generizations with `c 0 = z`, a map `y : Fin (m + 1) → X` with
  `y 0 = z`, `y i ∉ X.basicOpen f`, `c (Fin.last _) ⤳ y i` for all `i`, and
  `y i.succ ⤳ y i.castSucc`, `y i.succ ≠ y i.castSucc` for all `i : Fin m`.

## Proofs

`fromSpecStalk_mem_basicOpen_iff`: the preimage of `X.basicOpen f` is the basic open set of the
image of `f` under the map on global sections (`Scheme.preimage_basicOpen_top`), which is the
germ (`Scheme.fromSpecStalk_appTop`); on an affine scheme the basic open set of a section is
`PrimeSpectrum.basicOpen` (`basicOpen_eq_of_affine`).

`exists_chain_of_le_ringKrullDim_stalk`: since `Order.height ⊤ = Order.krullDim` in the prime
spectrum of a local ring (`Order.height_top_eq_krullDim`; the top element is the closed
point), `Order.exists_series_of_le_height` gives an `LTSeries` `P` of length `m` ending at the
closed point. Put `c i = X.fromSpecStalk x (P i.rev)`. Then `c 0` is the image of the closed
point, which is `x` (`Scheme.fromSpecStalk_closedPoint`). Inclusions of primes are
specializations (`PrimeSpectrum.le_iff_specializes`), and continuous maps preserve them.
Distinctness follows from the injectivity of the embedding.

`exists_chain_in_zeroLocus`: every `c i` specializes to `z`, so lies in the range of
`φ = X.fromSpecStalk z`; choose primes `P i` with `φ (P i) = c i`. Then `P 0` is the closed
point, and `P (i + 1) < P i` (specialization transfers along the embedding, and the inequality
is strict since the `c i` are distinct). The germ of `f` at `z` is a nonunit
(`Scheme.mem_basicOpen_top`), so it lies in the maximal ideal, the last term of the series
`k ↦ P k.rev`. `PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last` gives a series `Q` of the
same length with `Q 0 = P (m + 1)`, last term the closed point, and the germ in `Q 1`. Put
`y i = φ (Q i.rev.succ)`. Then `y 0 = φ (closed point) = z`. Each `Q i.rev.succ` lies above
`Q 1`, so it contains the germ, and the basic open criterion puts `y i` outside `X.basicOpen
f`. Each `Q i.rev.succ` contains `Q 0`, which gives `c (m + 1) ⤳ y i`. Consecutive terms of
`Q` give the specializations and, by injectivity, the distinctness.
