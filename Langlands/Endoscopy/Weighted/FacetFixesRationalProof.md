# Rational split-bound lattices detect the full fixer: proof

Module `Langlands.Endoscopy.Weighted.FacetFixesRationalProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.FixesRationalStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetKP`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.FixesRational.fixesRational`. The statement is about a
chart `C` that realizes a transport table `t` and an admissible position `v`
(`t.Position v`); its other hypotheses (`WaldspurgerGood N (ringChar k)`,
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`) are not used by the proof. It says that a
rational point `h` satisfies `C.Fixes v h` exactly when `valuationHeight C.G h = 0` and, for
every depth `d : ℚ` and rational Lie vector `X`,
`C.splitBound v d (extend (h • X)) ↔ C.splitBound v d (extend X)`, where `extend` is
`GeometricLie.extend (SeparableClosure F) C.G`. By `Chart.fixes_iff`, `C.Fixes v h` asks the
same equivalence for every geometric Lie vector in place of the extensions of rational ones,
with `h` acting through `C.geometricAdjoint h`.

Notation: `Ω = SeparableClosure F`, `ν` the valuation
`LocalField.algebraicExtensionAddValuation F Ω` (normalized so that a uniformizer of `F` has
value `1`), `U = inertiaFixedField F`, `E = B.tameField` the framed tame field,
`q = Nat.card 𝓀[F]`, and `L_d` the set of geometric Lie vectors `Y` with
`C.splitBound v d Y`. The auxiliary lemmas live in the namespace
`Langlands.Endoscopy.Weighted.Facet.FixesRational`.

## The two directions

The forward direction is `Chart.extend_smul`: `extend (h • X) = C.geometricAdjoint h (extend X)`.

For the converse, let `T = C.geometricAdjoint h`. A geometric vector `W` fixed by every element
of `Gal(Ω/F)` is `extend X` for a rational vector `X` (`GeometricLie.fixedEquiv` is
surjective), so the hypothesis gives: `T` carries every Galois-fixed vector of `L_d` into
`L_d`. The lemma `preserve` (below) upgrades this to `T (L_d) ⊆ L_d` for all `d`. The hypothesis
also holds for `h⁻¹` (apply it to `h⁻¹ • X`), so `C.geometricAdjoint h⁻¹` preserves every
`L_d` as well. Since `C.geometricAdjoint` is a monoid homomorphism, the two inclusions give
`T Y ∈ L_d ↔ Y ∈ L_d`, which together with the valuation height is `C.Fixes v h` by
`Chart.fixes_iff`.

All of `preserve` works for an arbitrary `Ω`-linear endomorphism `T` of the geometric Lie
algebra with this property. The lattices are stable under `Gal(Ω/F)` because `v` is a position
(`Chart.Realizes.position_iff`, giving `C.GaloisStable v`). The elementary facts used
throughout are `splitBound_zero`, `splitBound_add`, `splitBound_sum` and `splitBound_smul`:
`L_d` is an additive subgroup, and a scalar of value at least `d' - d` carries `L_d` into
`L_{d'}`.

## Values of residue lifts and integers

`addValuation_eq_zero_of_reduce`: an element of the piece of value `0` of the tame grading with
nonzero reduction has value `0`. Consequently (`addValuation_natCast`) a natural number prime to
the characteristic of `k` has value `0`; it reduces to its own nonzero image. The integers
`q ^ m - 1` with `m > 0` are prime to the characteristic (`natCast_card_pow_sub_one_ne_zero`,
using `FieldFrame.card`), and integers have nonnegative value
(`addValuation_intCast_nonneg`).

## Unramified descent

`exists_frobenius` chooses a lift `φ'` of the arithmetic Frobenius
(`exists_fixedField_arithmeticFrobenius`). It acts on residues as `y ↦ y ^ q`, and a geometric
vector with coordinates in `U` that `φ'` fixes is fixed by all of `Gal(Ω/F)`. On a finite
extension of `F` inside `U` the powers of the Frobenius realize every automorphism, so every
Galois element agrees with some `φ' ^ n` on the coordinates.

`inertia_preserve`: if `V ∈ L_d` is fixed by every automorphism fixing `U`, then `T V ∈ L_d`.
The coordinates of `V` lie in `U`, and some power `φ' ^ f` with `f > 0` fixes them
(`exists_pow_fix`). Let `ζ` be a primitive root of unity of order `q ^ f - 1` in the algebraic
closure of `k` and `α` its lift `P.sectionAt 0 tame_zero ζ`. Then:

* `(φ' ^ i) α` is the lift of `ζ ^ (q ^ i)`; so `φ' ^ f` fixes `α`, and `(φ' ^ i) α ≠ α` for
  `0 < i < f`, since `ζ ^ (q ^ i) ≠ ζ` there and the reductions differ;
* `ν α = 0`, and `α ^ N = 1` for `N = q_k ^ M - 1` (with `q_k = Nat.card k`) given by
  `TameGrading.teich_order`; `N` is prime to the characteristic, so `ν N = 0`.

The vectors `Z l = ∑_{i<f} φ' ^ i • (α ^ l • V)` have coordinates in `U` and are fixed by `φ'`,
hence by all of `Gal(Ω/F)`. They lie in `L_d` by Galois stability. For each `i < f`, the sum
`∑_{l<N} (α⁻¹ (φ' ^ i) α) ^ l` is `N` for `i = 0`. For `0 < i < f` it vanishes, being a
geometric sum of an `N`-th root of unity different from `1` (`geom_sum_eq`). Hence
`V = ∑_{l<N} (α⁻¹) ^ l N⁻¹ • Z l` exactly, with coefficients of value `0`, and
`T V = ∑_l (α⁻¹) ^ l N⁻¹ • T (Z l) ∈ L_d`.

## Ramified descent

`tame_preserve`: if `W ∈ L_d` is fixed by every automorphism fixing `E`, then `T W ∈ L_d`.
The coordinates of `W` lie in `E`, hence in one stage `U(ϖ)`, `ϖ = B.root m`, for some tame
index `m` (`Denominator.exists_common_stage`). The stage has exactly `m` embeddings `ψ` over `U`
into `Ω` (`card_stage_emb`), each extended to some `g_ψ ∈ Gal(Ω/F)` fixing `U`
(`exists_extend`). Put

  `V j = m⁻¹ • ∑_ψ g_ψ • ((ϖ⁻¹) ^ j • W)`.

Composing the embeddings with an automorphism fixing `U` permutes them, so each `V j` is fixed
by inertia, as in `LiftGrade.exists_good_inertia`. Since `ν ϖ = 1 / m` (`TameFrame.addValuation_root`),
`V j ∈ L_{d - j/m}`. For each `ψ`, `η_ψ = ϖ / g_ψ ϖ` is an `m`-th root of unity
(`TameFrame.root_pow`), and `η_ψ = 1` only for the inclusion of the stage, because an embedding
of `U(ϖ)` is determined by the image of `ϖ` (`IntermediateField.adjoin_algHom_ext`). Hence
`∑_{j<m} η_ψ ^ j` is `m` for the inclusion and `0` otherwise, and

  `∑_{j<m} ϖ ^ j • V j = W`.

By `inertia_preserve`, `T (V j) ∈ L_{d - j/m}`, so `T W = ∑_j ϖ ^ j • T (V j) ∈ L_d`.

## All vectors

`preserve`: `T (L_d) ⊆ L_d`. Write `Y ∈ L_d` as `C.expand (ξ, z)`. With a `ℤ`-basis `b` of the
character lattice `D.X` (`Module.finBasis`), `ξ = ∑_i ξ (b i) • ε_i`, where `ε_i` is the
coordinate function of `b i` with integer values. The vector `C.expand (ε_i, 0)` is the tame
expansion of a point with coordinates in `E`. It is therefore fixed over `E`
(`LiftGrade.smul_tameExpand_of_fix`), and it lies in `L_0` because integers have nonnegative
value. Each root vector `C.root a` is fixed over `E` (`Chart.Realizes.tame`) and lies in
`L_{v(a)}` (`Chart.splitBound_root_iff`). Thus

  `Y = ∑_i ξ (b i) • C.expand (ε_i, 0) + ∑_a z a • C.root a` (`Chart.roots`),

and `ν (ξ (b i)) ≥ d`, `ν (z a) ≥ d - v(a)` by `Y ∈ L_d`. By `tame_preserve` and
`splitBound_smul`, every summand of `T Y` lies in `L_d`.
