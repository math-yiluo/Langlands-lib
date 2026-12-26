# Roots of a diagonalized torus: polynomial root curves versus Cartan weights

The module `Langlands.Group.DiagonalTorusRoots` (namespace `Langlands.Group.DiagonalTorusLie`)
counts the dimension of the Lie algebra of a matrix group by its roots with respect to a
diagonalized torus. It continues `Langlands.Group.DiagonalTorusLieAlgebra`, whose setting and
notation it uses. There is a lattice `X`, a torus `j : (Multiplicative X →* ℂˣ) →* GL_n(ℂ)`
diagonalized by `p` with weights `w : Fin n → X`, and the linear map `torusLie p w` from
`X →+ ℂ` onto the Lie algebra of the torus.

## Root curves

`IsCurveRoot G j x` says that `x ∈ X` is the weight of an algebraic root subgroup of `G`. That is,
`x ≠ 0`, and there is an injective map `u : ℂ → GL_n(ℂ)` with values in `G` such that
`u (r + s) = u r · u s`, the entries of `u r` are polynomials in `r`, and
`j z · u r · (j z)⁻¹ = u (z(x) · r)` for every character `z`. Its body is the same as that of
`Langlands.Stabilization.Elliptic.IsDualRoot` with `G` the dual group.

## Main result

`finrank_lieAlgebra_eq`. Let `G` be a polynomially defined subgroup of `GL_n(ℂ)` that contains the
torus, in which the torus is its own centralizer, and whose Lie algebra has central radical. Let
`X` be free and `j` injective. Then

    finrank ℂ (lieAlgebra G hG) = finrank ℂ (X →+ ℂ) + Nat.card {x : X // IsCurveRoot G j x}.

This combines three results:
- `Langlands.Algebra.HarishChandra.finrank_eq_finrank_cartan_add_card`: dimension = dimension of a
  Cartan subalgebra + number of roots.
- `isCartanSubalgebra` and `torusCartanEquiv` from `Langlands.Group.DiagonalTorusLieAlgebra`: the
  Lie algebra of the torus is a Cartan subalgebra, isomorphic to `X →+ ℂ`.
- `card_weights_eq_card_roots`: the roots of that Cartan subalgebra, i.e. the nonzero weights
  `α` with `weightSpace (lieAlgebra G hG) α ≠ ⊥`, are as many as the `x` with `IsCurveRoot G j x`.
  The bijection sends `x` to the weight `torusLie H ↦ H x`.

## Supporting lemmas

- `exists_addMonoidHom_ne_zero`, `exists_char_apply_eq`: in a free lattice, a nonzero `x` has
  `H x ≠ 0` for some additive `H : X →+ ℂ`, and `z(x)` takes any prescribed value in `ℂˣ` for
  some character `z`. For the second, take `z = expChar (log c / H x • H)`.
- `commutator_pow`, `isNilpotent_of_commutator`: if `A V - V A = c V` with `c ≠ 0`, then
  `A V^m - V^m A = m c V^m`. Taking traces gives `tr (V^m) = 0` for all `m ≥ 1`, so `V` is
  nilpotent (`Langlands.RealReductive.isNilpotent_of_complex_power_traces`).
- `conj_commutator_torusLie_apply`, `conj_conj_apply`: in the basis given by `p`, the commutator
  with `torusLie H` multiplies the `(i, k)` entry by `H (w i) - H (w k)`, and conjugation by
  `j z` multiplies it by `z (w i) · z (w k)⁻¹`.
- `commutator_torusLie_of_conj`: if `j z · V · (j z)⁻¹ = z(x) V` for every character `z`, then
  `[torusLie H, V] = H x · V` for every `H`.
- `eq_of_commutator_torusLie`: if `[torusLie H, V] = c H · V` for all `H` and the `(i, k)` entry
  of `p V p⁻¹` is nonzero, then `c H = H (w i - w k)`.

## From root curves to weights

`exists_mem_of_isCurveRoot` handles a root curve `u` with weight `x`. By
`Langlands.Stabilization.Elliptic.DualModel.CurveExponential`, `u r = exp (r V)` where `V` is the
velocity. `V` is nonzero (`PolyCurve.velocity_ne_zero`) and lies in `lieAlgebra G hG`. The
conjugation rule for `u` gives `j z · V · (j z)⁻¹ = z(x) V`
(`Langlands.Endoscopy.Cover.RootsForward.velocity_conj`). Hence `[torusLie H, V] = H x · V`.

## From weights to root curves

`isCurveRoot_of_commutator` handles a nonzero `V ∈ lieAlgebra G hG` with
`[torusLie H, V] = H x · V` for all `H`, where `x ≠ 0`:
- `V` is nilpotent by `isNilpotent_of_commutator` (choose `H` with `H x ≠ 0`).
- Write every character as `expChar H`. Then `j z · V · (j z)⁻¹ = z(x) V`
  (`conj_expUnit_of_commutator`).
- Let `u r = exp (r V)`. It is additive, lies in `G` (`expUnit_complex_smul_mem`), and has the
  conjugation rule. Its entries are polynomials in `r`, because the exponential series of the
  nilpotent `V` is finite (`Langlands.Group.Mostow.exp_smul_eq_sum_of_pow_eq_zero`).
- `u` is injective. If `u (r - s) = 1` with `r ≠ s`, then conjugating by characters with
  arbitrary `z(x)` (`exists_char_apply_eq`) gives `u c = 1` for every `c`. So `exp (t V) = 1` for
  all real `t`, which forces `V = 0` (`mem_of_forall_expUnit_sub_one_mem`).

## Proof of `card_weights_eq_card_roots`

Through `torusCartanEquiv`, a vector `v` of the Lie algebra of `G` lies in the weight space of
`α` exactly when `[torusLie H, v] = α (torusLie H) · v` for all `H`. The map sends `x` to
`torusLie H ↦ H x`.
- It is well defined by `exists_mem_of_isCurveRoot`.
- It is injective by `eq_of_forall_addMonoidHom`.
- It is surjective: take a nonzero `v` in the weight space of a root `α` and a nonzero entry
  `(i, k)` of `p v p⁻¹`. By `eq_of_commutator_torusLie`, `α` is the weight of `x = w i - w k`.
  Here `x ≠ 0` because `α ≠ 0`, and `IsCurveRoot G j x` holds by `isCurveRoot_of_commutator`.
