# The push-out of the canonical rigid extension

`Langlands.Endoscopy.Rigid.pushoutRealization` proves
[`PushoutRealizationStatement`](IsocrystalStatement.md). Let `F` be a nonarchimedean local
field of characteristic zero, `K` a separable closure and `Γ = Gal(K/F)`. Given a canonical
extension `W` of `Γ` by `u(K)` and a distinguished extension `𝓔` of `Γ` by `𝔻(K)`, the theorem
constructs a continuous homomorphism `W → 𝓔` over `Γ` restricting to `phiToD` on `u(K)`.
These are the three conditions of [`IsPushoutMap`](Isocrystal.md).

This is diagram (3.13) of T. Kaletha, *Rigid inner forms vs isocrystals*, §3.3, p. 8 of
arXiv:1502.00650v2. Lemma 3.1 there identifies the finite components of `φ` by the inverse
norm. For the normalization of the canonical class see also T. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016), §§3.1–3.2, especially the proof of
Theorem 3.1 and Proposition 3.2.

## Comparing the cocycles

Take the continuous sections `s` and `t` in the two hypotheses, with cocycles `ξ` and `η`.
For an open normal subgroup `N` put `n = [Γ : N]`. The definition of
[`UExtension.IsCanonical`](Gerbe.md) gives invariant `−1/n` for the character of `ξ` at
`Level.ofSubgroup N` with coefficient `1`. The `N`-component of `phiToD` is the inverse of
this character, so `HasInvariant.inv'` gives invariant `1/n` for `φ(ξ)` at `N`. This is also
the invariant of `η` at `N`. Thus `HasInvariant.mul`
and inversion give invariant zero for each component of

\[
c(\sigma,\tau)=\varphi(\xi(\sigma,\tau))\,\eta(\sigma,\tau)^{-1}.
\]

The character pairing in `IsCanonical` supplies the invariant calculation directly.
The lemma `scalar` applies injectivity of `Local.invariant` to the class witnessing
`HasInvariant` and uses `cohomologyπ_two_eq_zero_iff` to obtain a locally constant
`Kˣ`-valued cochain `x_N` with coboundary `c_N`.

## Choosing compatible cochains

The lemma `lift` works with the group `A` of locally constant maps `Γ → Kˣ` and the
homomorphism

\[
  (\delta x)(\sigma,\tau)=\sigma(x(\tau))\,x(\sigma\tau)^{-1}x(\sigma).
\]

Its kernel is divisible. By Hilbert 90 (`exists_eq_of_crossedHom`), every kernel element
has the form `σ ↦ σ(a)/a`. For any positive integer `m`, take an `m`-th root `z` of `a`
in `Kˣ` by `exists_units_pow_eq`. Then `σ ↦ σ(z)/z` is locally constant, belongs to the
kernel and has the required `m`-th power.

In `project`, Baer's criterion (`Module.Baer.of_divisible`) extends the identity of
`ker δ` to a retraction `R` on `A`. The homomorphism `p(x) = x/R(x)` preserves the
coboundary and takes equal values on cochains with the same coboundary. If `N' ≤ N`
and `m = [N : N']`, the relation defining `DPoints` gives
`δ(x_{N'}^m) = c_{N'}^m = c_N = δ(x_N)`. Consequently

\[
  p(x_{N'})^m = p(x_{N'}^m) = p(x_N).
\]

Thus `b(σ)_N = p(x_N)(σ)` defines a cochain `b` into `𝔻(K)` with `δb = c`.
Each coordinate is locally constant, so `b` is continuous for the inverse limit topology.
This argument uses one algebraic retraction for all levels.

## Constructing the map

Set `t'(σ) = incl_𝓔(b(σ)) t(σ)`. This is a continuous section. The conjugation law of `𝓔`
(`mul_section`) and `δb = φ(ξ) η⁻¹` give

\[
 t'(\sigma)t'(\tau)=\operatorname{incl}_{\mathcal E}(\varphi(\xi(\sigma,\tau)))\,t'(\sigma\tau).
\]

The lemma `transport` now uses [`UExtension.coord`](GerbeUniqueness.md) to define

\[
 f(\operatorname{incl}_W(x)s(\sigma))
   =\operatorname{incl}_{\mathcal E}(\varphi(x))\,t'(\sigma).
\]

The finite projections are continuous and `levelCharacter_smul` gives equivariance, so
`φ` is continuous and equivariant. The formula for multiplication in section coordinates
then proves multiplicativity of `f`. Continuity follows from `UExtension.continuous_coord`
and the continuous maps in the formula. Projection gives `σ`. Finally, taking `σ = 1`
and cancelling `f(s(1)) = t'(1)` gives the restriction to `u(K)` without a normalization
assumption on either section.
