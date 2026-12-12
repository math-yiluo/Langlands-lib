# Detecting a positive density through an injective map to a compact space

The module proves one lemma of measure theory on locally compact spaces.

- `TemperedOpposite.exists_integral_comp_mul_pos`: let `X` be a normal, Hausdorff, locally
  compact Borel space with a regular measure `μ` that is positive on nonempty open sets, let
  `π : X → Y` be continuous and injective into a compact Hausdorff space `Y`, and let
  `a : X → ℝ` be continuous and `μ`-integrable with `a(x₀) > 0`. Then some continuous
  `h : Y → [0, 1]` has `∫ h(π x) a(x) dμ(x) > 0`.

It is used with `X = N̄` (the opposite unipotent radical with a Haar measure),
`Y = G ⧸ Z_G(A) N` and `π(n̄) = n̄ Z_G(A) N` in `TemperedOppositeNonvanishing`.

## Proof

Put `c = a(x₀)/2` and `U = {a > c}`, an open neighbourhood of `x₀`; choose a compact
neighbourhood `V ⊆ U` of `x₀`, so `μ(V) > 0`. Continuous compactly supported functions are
dense in `L¹(μ)` for a regular measure (Mathlib's
`MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le`), which gives a continuous
compactly supported `b` with `∫ |a - b| dμ ≤ c μ(V)/2`. The compact sets `π(V)` and
`π(supp b \ U)` are disjoint because `π` is injective and `V ⊆ U`, so Urysohn's lemma on the
compact Hausdorff (hence normal) space `Y` (`exists_continuous_zero_one_of_isClosed`) gives a
continuous `h : Y → [0, 1]` equal to `1` on the first and `0` on the second. Pointwise
`h(π x) a(x) ≥ c · 1_V(x) - |a(x) - b(x)|`: on `V` the left side is `a(x) > c`; off `V`, if
`x ∈ U` the left side is nonnegative, if `x ∈ supp b \ U` it is `0`, and otherwise `b(x) = 0` and
`h(π x) a(x) ≥ -|a(x)| = -|a(x) - b(x)|`. Integrating,
`∫ h(π x) a(x) dμ ≥ c μ(V) - c μ(V)/2 > 0`.

The separation argument is standard; it is the elementary step that replaces, in the
nonvanishing of the scalar opposite integral, the choice of a vector supported near the open
cell (Wallach, *Real Reductive Groups I*, 1988, Lemma 5.3.1(2), printed pp. 144–145).
