# Continuation of the dual identity of the auxiliary test vectors

The module `RationalWeakExpansionAuxiliaryPositivePairing` proves two pairing identities for the
auxiliary dual vector `ǔ` at a single unramified parameter `z`. Write `F₊(z)` and `F₋(z⁻¹)`
for the signed factors `cFactorOnCompact`. On the lower group let `B_L` be the pullback of `B`
along the inverse lower Levi conjugation `eₛ⁻¹`. The image of `F₋` and the test section `t`
lie in the compact picture for the pullback of `B^∨` along `eₛ⁻¹`. The section equivalence
`δ` is `compactInductionPictureEquiv` for the inverse of `contragredientPullbackIso eₛ⁻¹ B`.
It puts those sections in the compact picture for `B_L^∨`, the second argument of
`⟨·,·⟩_{K'}`. With `μ` and `μ'` the upper and lower compact test support masses and `γ` the
source gamma, the two identities are

- (A1) `μ' ⟨s, ǔ⟩_K = μ ⟨F₊(z) s, δ t⟩_{K'}` for every section `s` that is right invariant under
  `Q ∩ K`;
- (A2) `γ⁻¹ μ' ⟨F₊(z) v, δ (F₋(z⁻¹) ǔ)⟩_{K'} = μ ⟨F₊(z) v, δ t⟩_{K'}` for every `v`.

The vector `ǔ` depends on `z`. This module holds the linear algebra that replaces `ǔ` by a
finite family `b₁, …, b_r` of dual vectors that does not depend on `z`. It also proves the
continuation of the resulting scalar identity from a nonempty open set of parameters to all
parameters. Everything here is abstract: vector spaces, linear maps and bilinear forms over
`ℂ`, and polynomial families of operators on the unramified characters of a connected
reductive group.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- Théorème IV.1.1, printed p. 278 (one-based PDF p. 44): the intertwining integral
  `J_{P'|P}(π ⊗ χ)` converges on a cone of parameters, and the operator so defined on that
  cone is rational.
- V.1.1 (4), printed pp. 291–292 (one-based PDF pp. 57–58): the statement `γ(P, 1, ω) =
  γ(G|M')⁻¹` for `P ⊂ P'`, which the dual identity of the auxiliary test vectors serves.

Waldspurger computes the scalar in (4) from the asymptotics of `⟨π(a)v, v̌⟩` for
`a ∈ A_{M'}`. The Library proves an identity on the common convergence domain of the
intertwining integrals. Théorème IV.1.1 gives the rationality used to clear denominators.
The polynomial equality then holds at all parameters, and the original identity is recovered
where both signed factors have nonzero denominators.

## Statements

### Linear algebra (section `Algebra`)

Let `Sp`, `Sm` be complex vector spaces and `βK : Sp × Sm → ℂ` a bilinear form that is
nondegenerate in its second argument (`hβK`: if `βK(s, y) = 0` for all `s`, then `y = 0`).
Let `e : Sp → Sp` be linear with `e s = ∑ⱼ cⱼ(s) uⱼ` for linear forms `cⱼ` and vectors `uⱼ`
(`he`), and let `bⱼ ∈ Sm` represent `cⱼ`, that is `βK(s, bⱼ) = cⱼ(s)` (`hb`). Let `Lt` be a
linear form on `Sp`.

- `eq_sum_of_projection_pairing`: let `mu, mu' ∈ ℂ` with `mu' ≠ 0`. If `y ∈ Sm` satisfies
  `βK(s, y) = βK(e s, y)` (`hy`) and `mu' βK(e s, y) = mu Lt(e s)` (`hA`) for all `s`, then
  `y = ∑ⱼ (mu mu'⁻¹ Lt(uⱼ)) bⱼ`.
- `sum_dualIdentity_of_projection_pairing`: in addition let `mu ≠ 0`, `gam ∈ ℂ`, `Φ` a linear
  form on `Sm` and `v ∈ Sp` with `gam⁻¹ mu' Φ(y) = mu Lt(v)` (`hΦ`). Then
  `gam⁻¹ ∑ⱼ Lt(uⱼ) Φ(bⱼ) = Lt(v)`.

In the application, `e` is the averaging projection onto the vectors fixed by `Q ∩ K`, the
`uⱼ` are a basis of its finite-dimensional range, `βK` is the pairing at `K`, `y = ǔ`,
`Lt(s) = ⟨F₊(z) s, δ t⟩_{K'}` and `Φ(b) = ⟨F₊(z) v, δ (F₋(z⁻¹) b)⟩_{K'}`. Then (A1) gives
`hA` and (A2) gives `hΦ`, yielding the identity in the fixed family

`γ⁻¹ ∑ⱼ ⟨F₊(z) uⱼ, δ t⟩_{K'} ⟨F₊(z) v, δ (F₋(z⁻¹) bⱼ)⟩_{K'} = ⟨F₊(z) v, δ t⟩_{K'}`.

### Clearing denominators (section `Clearing`)

Let `β : Tp × Tm → ℂ` be bilinear, `τ ∈ Tm`, `a ∈ ℂ`, `uⱼ ∈ Sp` and `bⱼ ∈ Sm`.

- `clearedDualIdentity_of_eq`: let `Ap, Np : Sp → Tp` and `Am, Nm : Sm → Tm` be linear with
  `Np = dp Ap` and `Nm = dm Am`. If
  `a ∑ⱼ β(Ap uⱼ, τ) β(Ap v, Am bⱼ) = β(Ap v, τ)`, then
  `a ∑ⱼ β(Np uⱼ, τ) β(Np v, Nm bⱼ) = dp dm β(Np v, τ)`.
- `dualIdentity_of_cleared`: conversely, if
  `a ∑ⱼ β(Np uⱼ, τ) β(Np v, Nm bⱼ) = dp dm β(Np v, τ)` with `dp ≠ 0` and `dm ≠ 0`, then the
  maps `dp⁻¹ Np` and `dm⁻¹ Nm` satisfy the uncleared identity.

### Continuation (section `Continuation`)

Let `M` be a connected reductive group over a nonarchimedean local field `F` (`hM`), with the
continuity hypothesis `hp` of `rationalUnramifiedPolynomial_eq_zero_of_isOpen`. Write `X` for
its unramified characters (built from `rationalNormCharacters M`).

- `clearedDualIdentity_continuation`: let `Np : X → (Sp → Tp)` and `Nm : X → (Sm → Tm)` be
  polynomial operator families on all of `X` (`IsPolynomialOperatorOn Set.univ`), and let
  `dp`, `dm` be regular functions on `X`. Suppose that
  `a ∑ⱼ β(Np(y) uⱼ, τ) β(Np(y) v, Nm(y⁻¹) bⱼ) = dp(y) dm(y⁻¹) β(Np(y) v, τ)` for every `y` in
  a nonempty open set `D ⊆ X`. Then the same identity holds for every `x ∈ X`.

## Proofs

- `eq_sum_of_projection_pairing`: by nondegeneracy it suffices to pair the difference with an
  arbitrary `s`. By `hy`, `βK(s, y) = βK(e s, y) = mu'⁻¹ mu Lt(e s)`, and
  `Lt(e s) = ∑ⱼ cⱼ(s) Lt(uⱼ)` by `he`. By `hb`, the pairing of `s` with the sum is
  `∑ⱼ mu mu'⁻¹ Lt(uⱼ) cⱼ(s)`. The two expressions agree term by term.
- `sum_dualIdentity_of_projection_pairing`: substitute the expansion of `y` into `hΦ`. After
  multiplying out, the left side is `mu` times `gam⁻¹ ∑ⱼ Lt(uⱼ) Φ(bⱼ)`. Cancel `mu ≠ 0`.
- `clearedDualIdentity_of_eq` and `dualIdentity_of_cleared`: each summand on the left
  scales by `dp² dm` (respectively `dp⁻² dm⁻¹`) and the right side by `dp` (respectively
  `dp⁻¹`). Pull these factors out of the sum and use the hypothesis.
- `clearedDualIdentity_continuation`: the Library lemma `IsPolynomialOn.inversion` makes
  `y ↦ Nm(y⁻¹) bⱼ` and `y ↦ dm(y⁻¹)` polynomial. Applying the Library lemma
  `IsPolynomialOn.bilinear` to `β` and to the multiplication of `ℂ` makes each summand on the
  left polynomial, and `IsPolynomialOn.sum` makes the sum polynomial. The same lemmas make
  the right side polynomial. The difference of the two sides vanishes on `D`, so it vanishes
  on all of `X` by `rationalUnramifiedPolynomial_eq_zero_of_isOpen`.
