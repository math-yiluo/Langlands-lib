# Proof of positivity of orbital integrals near the point

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalPositivityProof`
proves `OrbitalPositivityStatement` as the theorem `orbitalPositivity`.

## Auxiliary results

- `SimultaneousTransfer.TwistedSpace.continuous_conj`: for a topological twisted space, the map
  `(x, q) ↦ x⁻¹ q x` is jointly continuous, as the composite of the two
  actions.
- `conj_conj`, `SimultaneousTransfer.TwistedSpace.conj_one`: conjugation is a right action,
  `B.conj x (B.conj y q) = B.conj (y * x) q` and `B.conj 1 q = q`.
- `isConjugate_conj`: conjugates of points of the class of `p` lie in the
  class.
- `classAction B p`: the left action `g • q = B.conj g⁻¹ q` of `G` on the
  class `O = {q | B.IsConjugate ⊤ p q}`, as a subtype.
- `exists_nhds_conj_mem_centralizer_mul`: let `G` be locally compact and
  second countable, `X` locally compact Hausdorff, and `O` locally closed.
  For every neighbourhood `S` of `1` in `G` there is a neighbourhood `W` of
  `p` in `X` such that `B.conj x p ∈ W` implies `x = z * w` with `z` in the
  centralizer of `p` and `w ∈ S`.
- `orbitMeasure_pos_of_isOpen`: the quotient measure of an orbit measure
  gives positive mass to every nonempty open subset of `H\G`.

## The open mapping step

`O` is locally compact (`IsLocallyClosed.locallyCompactSpace`) and
Hausdorff, hence a Baire space. `G` is σ-compact, since it is locally
compact and second countable. The action `classAction` is jointly
continuous by `SimultaneousTransfer.TwistedSpace.continuous_conj` and transitive on `O`. Mathlib's
`smul_singleton_mem_nhds_of_sigmaCompact`, applied to the neighbourhood
`S⁻¹` of `1`, shows that `S⁻¹ • {p}` is a neighbourhood of `p` in `O`. By
`mem_nhds_subtype` it contains the trace on `O` of a neighbourhood `W` of
`p` in `X`. If `B.conj x p ∈ W`, then `B.conj x p = B.conj g⁻¹ p` for some
`g ∈ S⁻¹`. Hence `x * g` fixes `p`, and `x = (x * g) * g⁻¹` with
`g⁻¹ ∈ S`.

## Positivity of the quotient measure

The measure `m.ν` is regular and nonzero (`IsCompatible.regular`,
`IsCompatible.nonzero`), so it gives positive mass to some compact set `K`.
Let `A` be a nonempty open set containing a coset `H y`. The preimages of
`A` under the right translations `rightTranslate H g` are open and cover
`H\G`: the coset `H x` is carried into `A` by `g = x⁻¹ y`. Finitely many of
them cover `K`. Each has the measure of `A`, by the right invariance
`IsCompatible.right_invariant`. If `m.ν A = 0`, then `m.ν K = 0`, a
contradiction.

## The main proof

Let `S = {w | 0 < Re ω(w)}`, an open neighbourhood of `1` since `ω` is
continuous and `ω(1) = 1`. Take `W` from
`exists_nhds_conj_mem_centralizer_mul`. Let `f` be as in the statement.
Since `H` lies in the centralizer and `ω` is trivial there, the integrand at
`H x` is `ω(x) f(x⁻¹ p x)`.

- If `Re f(x⁻¹ p x) > 0`, then `x⁻¹ p x ∈ W`, so `x = z w` with `ω(z) = 1`
  and `w ∈ S`, and `Re ω(x) = Re ω(w) > 0`.
- Since `f` is real, `Re (ω(x) f(x⁻¹ p x)) = Re ω(x) · Re f(x⁻¹ p x)`.
  So the real part `g` of the integrand is nonnegative everywhere.
- The set `A = {x | 0 < Re (ω(x) f(x⁻¹ p x))}` is open, by continuity of
  `ω`, `f` and conjugation. It contains `1`, since `f p` is real,
  nonnegative and nonzero. Its image in `H\G` is open, because the quotient
  map is open (`leftQuotient_isOpenQuotientMap`). It is nonempty and lies in
  the support of `g`.
- By `orbitMeasure_pos_of_isOpen` the support of `g` has positive measure.
  Then `integral_pos_iff_support_of_nonneg` gives `∫ g dν > 0`, and
  `integral_re` identifies `∫ g dν` with the real part of the orbital
  integral.
