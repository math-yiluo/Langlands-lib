# Steinberg relations for torus-equivariant lifts through a central extension

The module `Langlands.Covering.KazhdanPatterson.TypeASteinbergLifting` (namespace
`Langlands.KazhdanPatterson.TypeALifting`) proves a lifting criterion for the type A Steinberg
relations.

Let `Ψ : E →* G` be a homomorphism whose kernel is central and `p` a family in `G`, indexed by
the roots of `typeASteinbergData r`, satisfying the Steinberg relations. The structure
`LiftData Ψ p y` records a family `y` in `E` with `Ψ ∘ y = p`, additive in the parameter
(`y_α(s) y_α(t) = y_α(s + t)`), and equivariant for the torus: for every
`δ : Fin (r + 1) → Fˣ` some element `g` satisfies `g y_{ij}(t) g⁻¹ = y_{ij}(δ_i δ_j⁻¹ t)` for
all roots at once.

`satisfiesSteinbergRelations` states that, for `r ≠ 1` and a field element `s ∉ {0, 1}`, such a
family satisfies the Steinberg relations. The proof works with a central correction rather than
with the raw commutator, which in general is neither central nor trivial.

* Since the kernel of `Ψ` is central, changing the two input lifts by central elements leaves
  their commutator unchanged. With the expected lift fixed, the commutator times the inverse of
  that lift maps to `1` in `G`, so this *correction* `c(t)` is central.
* For pairs of roots `(i, j)`, `(k, l)` with `j ≠ k` and `l ≠ i`, the relations (B) prescribe
  the commutator `1`; the correction is the commutator `c(t) = [y_{ij}(t), y_{kl}(u)]` itself
  (`commutator_lift_eq_one`). The case is decided by the root indices, not by whether the
  images happen to commute; (B) excludes opposite roots.
* For consecutive roots `(i, j)`, `(j, l)` the correction is
  `c(t) = [y_{ij}(t), y_{jl}(u)] y_{il}(tu)⁻¹`, with the inverse of `y_{il}(tu)`
  (`commutator_lift_consec`); its additivity in `t` also uses that `y_{ij}` and `y_{il}`
  commute, which is the first case.
* In both cases `c` is additive in `t` (by centrality), and `c(s t) = c(t)`: conjugating by the
  torus element for `δ` with `δ_i = s` (or `δ_j = s⁻¹`) fixes the central element `c(t)` and turns
  it into `c(s t)`. `eq_one_of_scale` shows that an additive function with `c(s t) = c(t)` for
  some `s ≠ 1` is trivial.

The relations (B) follow: the first case gives them for `j ≠ k` and `l ≠ i`, the consecutive
case for `j = k`, and for `l = i` (with `j ≠ k`) the consecutive case applied to the exchanged
pair `(k, i)`, `(i, j)` gives `[y_{ij}(t), y_{ki}(u)] = y_{kj}(-tu)` after inverting the
commutator.

This is the argument of R. Steinberg, *Lectures on Chevalley Groups* (2016), Chapter 7,
proof of Theorem 10, printed pp. 50–51 (PDF pp. 63–64), for the type A relations (source ID
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`). It is the step that uses an
element of the field other than `0` and `1`; an infinite field has one.
