# The Appell–Humbert Hermitian form of an ample line bundle is positive definite

`Langlands.AbelianScheme.ComplexAppellHumbert.complexAppellHumbertAmplePositive` proves the
published `ComplexAppellHumbertAmplePositiveStatement` (module
`ComplexAppellHumbertStatement`). Let `A` be an abelian scheme over `Spec ℂ`,
`u : ComplexExponential A` an exponential with period lattice `Λ`, `L` an ample line bundle on
`A`, and `(F, α, c)` an Appell–Humbert datum of `L`, i.e. `c.IsAppellHumbert F α`. With
`E = F.realForm` and `S(x, y) = E(i x, y)`, the theorem says `S(x, x) > 0` for every nonzero
`x ∈ ℂ^d`. Since `H(x, x) = E(i x, x)` for `H = appellHumbertHermitian E`, this says that `H`
is positive definite.

The proof uses the theta functions of `ComplexAppellHumbertTheta`: for a global section `s` of
`L^{⊗n}`, `θ_s` is entire, `θ_s(z + l) = e_l(z)^n θ_s(z)` for periods `l`, and `θ_s(z) ≠ 0`
exactly when `exp z` lies in the generation locus `X_s = L.sectionOpen s`.

## Implemented proof

**Choice of section.** Ampleness (`LineBundle.IsAmple`) gives `n ≥ 1` and a section `s` of
`L^{⊗n}` with the origin `exp 0` in `X_s` and `X_s` affine. By `theta_ne_zero_iff`,
`θ_s(0) ≠ 0`.

**Lattice lemmas** (section `Lattice`). For a full lattice `Λ` in a finite-dimensional real
space, the closure of a fundamental domain of a `ℤ`-basis is compact and meets every coset
(`exists_isCompact_sub_mem`, from Mathlib's `ZSpan.fundamentalDomain` and `ZSpan.fract`).
Hence a `Λ`-periodic function that is continuous on a closed `Λ`-invariant set `C` is bounded
on `C` (`exists_bound_of_periodic`).

**Form lemmas** (section `Forms`). Because `E` is alternating and `E(i x, i y) = E(x, y)`, `S`
is symmetric (`symm_I`), `S(t x, t x) = |t|² S(x, x)` for `t ∈ ℂ` (`apply_smul_self`), and
`S(z + w, z + w) = S(z, z) + 2 S(z, w) + S(w, w)` (`apply_add_self`). The absolute value of
the factor is `|e_l(z)| = exp(π S(z, l) + (π/2) S(l, l))` since `|α(l)| = 1`
(`norm_appellHumbertFactor`). If `S` is positive semidefinite and `S(x, x) = 0`, then
`S(x, y) = 0` for all `y` (`apply_eq_zero_of_nonneg`), all complex multiples of `x` have the
same property (`apply_smul_eq_zero`), and `S(z + t x, z + t x) = S(z, z)`
(`apply_add_smul_self`).

**The function `ψ`.** `thetaNorm c F s z = |θ_s(z)| exp(-(π n / 2) S(z, z))` is continuous. The
transformation law and the formula for `|e_l(z)|` make it `Λ`-periodic (`thetaNorm_add`), so it
is bounded by some `M` (`exists_thetaNorm_le`). Equivalently
`|θ_s(z)| ≤ M exp((π n / 2) S(z, z))` (`norm_theta_eq`).

**Step 1: `S` is positive semidefinite** (`nonneg_of_theta_ne_zero`). Suppose `S(y, y) < 0`.
Then `|θ_s(t y)| ≤ M exp((π n / 2) |t|² S(y, y)) ≤ M` for all `t ∈ ℂ`, so the entire function
`t ↦ θ_s(t y)` is bounded and, by Liouville's theorem
(`Differentiable.apply_eq_apply_of_bounded`), constant, equal to `θ_s(0)`. Letting `t = r`
real tend to infinity, the bound tends to `0` because `n ≥ 1`, so `θ_s(0) = 0`, a
contradiction.

**Step 2: theta functions are constant along the radical** (`theta_add_smul`). Let `x` satisfy
`S(x, y) = 0` for all `y`. For fixed `z`, `S(z + t x, z + t x) = S(z, z)`, so
`|θ_s(z + t x)| ≤ M exp((π n / 2) S(z, z))` for all `t`, and Liouville's theorem gives
`θ_s(z + t x) = θ_s(z)`.

**Step 3: regular functions on `X_s` are constant along the radical through the origin**
(`complexLocalValue_smul_eq`). Let `K = {z | ψ(z) = ψ(0)}`. It is closed and `Λ`-invariant, and
`ψ(0) ≠ 0` gives `θ_s ≠ 0` on `K`, so `exp z ∈ X_s` for `z ∈ K`. By Step 2 and
`apply_add_smul_self`, the whole line `{t x}` lies in `K`. For a regular function `g` on
`X_s`, `z ↦ g(exp z)` is continuous on `K` (it is analytic at each point of `K`) and
`Λ`-periodic, hence bounded on `K` by the lattice lemma. So `t ↦ g(exp(t x))` is a bounded
entire function, and Liouville's theorem gives `g(exp(t x)) = g(exp 0)`.

**Step 4: conclusion.** Suppose `x ≠ 0` and `S(x, x) = 0`; by Step 1 and the form lemmas, `x`
lies in the radical of `S`. For each `t ∈ ℂ`, Step 2 gives `exp(t x) ∈ X_s`, and Step 3 shows
that `exp(t x)` and `exp 0` give the same value to every regular function on the affine open
`X_s`. By `eq_of_forall_complexLocalValue_eq`, `exp(t x) = exp 0`, so `t x ∈ Λ`. The map
`t ↦ t x` from the connected space `ℂ` to the discrete group `Λ` is continuous, hence constant
(`PreconnectedSpace.constant`), so `x = 1 · x = 0 · x = 0`, a contradiction. Therefore
`S(x, x) > 0` for all `x ≠ 0`.

The proof depends only on the target statement module, the theta-function module and the
Library and Mathlib results named above. It does not use `ComplexPolarizationRiemannStatement`,
`ComplexPolarizationRiemannReductionStatement` or `ComplexRiemannFormRealizationStatement`.

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`. In this scan, PDF page `p` shows the printed pages
`2p − 10` and `2p − 9`.

- §3, printed pp. 25–26 (PDF pp. 17–18): if `H` is degenerate, theta functions are constant
  along cosets of its null space; if `H` is negative definite on a positive-dimensional complex
  subspace, the maximum principle forces every theta function to vanish. Hence `L(H, α)` is
  not ample unless `H` is positive definite.
- §3, printed pp. 29–30 (PDF pp. 19–20): the Theorem of Lefschetz, whose implication
  (1) ⇒ (2) is the analytic form of the statement proved here.

The implemented proof follows this argument with two changes. Liouville's theorem along
complex lines replaces the maximum principle, with boundedness coming from the periodic
function `ψ`. In the degenerate case, ampleness is used through an affine generation locus
`X_s` containing the origin and the separation of its complex points by regular functions,
instead of through the factorization of projective maps through a quotient torus.
