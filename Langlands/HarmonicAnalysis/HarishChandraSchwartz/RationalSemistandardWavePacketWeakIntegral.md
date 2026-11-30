# The weak-term integral in the common-Levi constant term

Waldspurger's Proposition VI.4.1(ii) computes the constant term of a one-orbit
wave packet `f = ∫_O μ(ω) E^G_P ψ_ω dω` along a semistandard parabolic `P'`
whose Levi is the Levi `M` of `P`. His proof first writes the constant term
`f^{(P')}(m)` as an integral `X^w` over the radical `U'` of weak constant terms
along the opposite parabolic `P̄'`. He then evaluates `X^w` with Proposition V.1.1
and the computation (6)–(10). This file defines the integrand of `X^w` and states
the two halves of the proof as separate propositions. It proves neither of them.

## The weak constant term along the opposite parabolic

Let `χ` be the presenting cocharacter of the index `q` of `P'`, so that
`P' = P(χ)`, `M' = Z(χ)(F)` and `U' = U(χ)(F)`. Then `P̄' = P(χ⁻¹)` and
`Ū' = U(χ⁻¹)(F)`. The theorem `levi_le_oppositeDynamicLevi` proves that the literal
Levi `levi q` lies in the Levi `Jacquet.dynamicLeviPoints χ⁻¹` of `P(χ⁻¹)`: the
centralizers of `χ⁻¹` and `χ` agree (`Dynamic.centralizer_inverseCocharacter`), and
the centralizer of `χ` is the Levi of `q` (`CocharacterPresentation.levi_eq`).

For a unit `τ` of `F` and a function `φ` on `G(F)`,
`oppositeWeakConstantTerm r τ φ m` is computed in two steps:

1. Take the constant term `φ_{P̄'}` of `φ` along `P(χ⁻¹)`, read along the powers
   of `χ(τ)⁻¹`. This is `Jacquet.dynamicConstantTerm`, Waldspurger's `f_P` of
   I.6.2, normalized by the modulus of `M'` on `Ū'`. When it exists it is finite
   under right translation by the powers of `χ(τ)⁻¹`; otherwise it is `0`.
2. Take its weak part `weakPart` along right translation by the powers of
   `χ(τ)⁻¹`, that is, the sum of its generalized eigencomponents with unitary
   eigenvalues, and evaluate at `m` in `M'`. The translation group is
   `Multiplicative ℤ`, acting through `zpowersHom` into `M'`.

When `τⁿ → 0` the powers of `χ(τ)⁻¹` contract `Ū'`, so step 1 is the usual
constant term along `P̄'`, with the cone of I.6.2 replaced by the powers of
`χ(τ)⁻¹`.

Waldspurger defines the weak constant term in III.5 (Lemma III.5.1, printed
pp. 269–271): for a function `f` in his space `A_w(G)`, `f^w_P` is the unique element
of `A_w(M)` with `δ_P(ma)^{-1/2} f(ma) − f^w_P(ma) → 0` as `a` tends to infinity in
`A_M` along `P`. For a coefficient of a tempered representation this is the sum of
the components of `f_P` whose exponents have real part zero. Step 2 gives the same
function. Since `χ(τ)⁻¹` lies in `A_{M'}`, the `χ(τ)⁻¹`-eigencomponents group the
`A_{M'}`-exponent components. By Casselman's criterion (Waldspurger, Proposition
III.2.2) every exponent `ξ` of the constant term along `P̄'` of a tempered
coefficient satisfies `|ξ(a)| ≤ 1` on the closed cone of `a ∈ A_{M'}` with
`|α(a)|_F ≤ 1` for the roots `α` of `A_{M'}` in `Ū'`. The point `χ(τ)⁻¹` lies in the
interior of that cone, so `|ξ(χ(τ)⁻¹)| = 1` exactly when the real part of `ξ` is
zero. This file uses only the definition by steps 1 and 2. It does not prove the
agreement with Waldspurger's `φ^w_{P̄'}`.

## The integrand

`commonLeviWeakIntegrand C hindex Q τ t q v m u` is the following orbit integral,
taken against the source packet density `GlobalForm.componentDensity` and the orbit
measure `GlobalSynthesis.componentOrbitMeasure`:

`e'(u) = ∫_O μ(ω) (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m) dω`.

Here `ρ(u) E^G_P ψ_ω` is the right translate `x ↦ E^G_P ψ_ω(x u)` of the orbit
coefficient `componentCoefficient`, and its weak constant term is
`oppositeWeakConstantTerm` for the presenting cocharacter `C.presentation q`. In
Waldspurger's notation this is `[(E^G_P ψ_ω)^{w,Ind}_{P̄'}(u, 1)](m)`, where
`f^{w,Ind}_P(g₁, g₂) = (ρ(g₁)λ(g₂)f)^w_P` and
`E^G_P(ρ₁(g₁)ρ₂(g₂)ψ)(x) = E^G_P ψ(g₂⁻¹ x g₁)`. The packet
`GlobalSynthesis.componentPacket` is the orbit integral of the same density times
the same coefficients, so it is `f = ∫_O μ(ω) E^G_P ψ_ω dω`.

Waldspurger takes the Iwasawa decomposition `u = ū m_{P̄'}(u) k_{P̄'}(u)` and writes
the integrand as `δ_{P̄'}(m_{P̄'}(u))^{1/2} e(u)`, with
`e(u) = ∫_O μ(ω) [(E^G_P ψ_ω)^{w,Ind}_{P̄'}(k_{P̄'}(u), 1)](m m_{P̄'}(u)) dω`. This
file uses the translate directly. Both forms agree because the constant term along
`P̄'` of a coefficient of an admissible representation is invariant under right
translation by `Ū'` (`Jacquet.dynamicConstantTerm_mul_radical`) and equivariant
under right translation by `M'` (`Jacquet.dynamicConstantTerm_mul_right`), and the
weak part commutes with right translation by `M'`, which centralizes `χ(τ)`.

## The two statements

Both statements carry the hypotheses of `CommonLeviConstantTermStatement` up to
Schwartz membership: a generic cocharacter (`IsGenericCocharacter`), a closed matrix
representation (`IsClosedSubgroup`), a special-vertex compact `K`
(`WeakExpansion.IsSpecialVertexCompact`), the source compact and Haar
compatibilities (`SourceCompactCompatibility`, `SourceLeviQuotientHaar`), and
Schwartz membership of the packets (`ComponentSchwartzMembershipStatement`). Both
quantify over every unit `τ` with `τⁿ → 0`, every component `t`, every index `q`
with `q.levi = t.1.levi`, every section `v` and every `m` in `levi q`. The measure
on `U'` is the Haar measure `subgroupCompactOpenHaar K hK (radical q) _`. The
element `a ∈ A_{M'}` of Waldspurger's proof, with `|α(a)|_F < 1` for every root
`α` of `P'`, corresponds to `χ(τ)`.

- `CommonLeviWeakIntegralStatement` asserts that the integrand is integrable on
  `U'`, and that the normalized induced constant term `constantTermInd` of the
  packet at the pair of identities equals the integral `∫_{U'} e'(u) du`. This is
  the identity `f^{(P')}(m) = X^w` together with the convergence of `X^w`. In
  Waldspurger's proof (printed pp. 306–310) it consists of:
  - step (1) (p. 307): `f^{(P')}(m) = δ_{P'}(m)^{1/2} lim_n ∫_{U'_n} f(m u') du'`
    with `U'_n = a^{-n}(H ∩ U')a^n`;
  - steps (2) and (3) (p. 307): by I.5 and Proposition I.4.3, the value at `a^{-n}`
    is replaced by the constant term along `P̄'`, which splits
    `f^{(P')}(m) = X^w + X^+` into weak and positive parts;
  - steps (4) and (5) (pp. 308–309): the bound on the positive part from Lemmas
    VI.2.2, VI.2.3 and II.1.1, which gives `X^+ = 0`;
  - the change of variables (p. 309):
    `X^w = lim_n ∫_{U'_n} δ_{P̄'}(m_{P̄'}(u'))^{1/2} e(u') du'`;
  - the convergence (p. 310): by VI.3 (5) and Lemma II.4.3 the integral over all of
    `U'` converges absolutely, so `X^w = ∫_{U'} δ_{P̄'}(m_{P̄'}(u'))^{1/2} e(u') du'`.
- `CommonLeviWeakIntegralIdentityStatement` adds the normalization hypothesis
  `LeviNormalizationMatches` and a system `lift` of compact Weyl lifts with
  `liftClass (lift w) = w` for every `w`, as in `CommonLeviConstantTermStatement`.
  It asserts that if the integrand is integrable on `U'`, its integral equals
  `sourceWeylScale`, which is `γ(G|M) c(G|M)²`, times the orbit integral of the
  Weyl conjugacy sum of `constantTermWeylOrbit` at the pair of identities. This is
  the right side of `CommonLeviConstantTermStatement` at `g = (1, 1)`. In
  Waldspurger's proof (printed pp. 310–313) this is the evaluation of `X^w`:
  - the regularization `X^w(ε)` and its continuity at `ε = 0` (Lemma II.3.4);
  - step (6): Proposition V.1.1 (p. 289) expands the weak constant term at a
    `G`-regular `ω` as a sum over `W(G|M)`, and Corollary V.2.3 (p. 294) extends the
    expansion to all of `O`; Corollary III.1.2 bounds the terms;
  - step (7): the integrals `X^w_s(ε)`, absolutely convergent by Lemmas II.3.4 and
    II.4.3, with `X^w(ε) = Σ_s X^w_s(ε)`;
  - steps (8)–(10): the limit as `ε → 0` of the inner integrals, computed with
    Proposition IV.2.1, IV.3 (4) and the identity
    `μ(ω) = γ(G|M)² c(G|M)² j(ω)^{-1}`.

The equalities of the two statements give the identity of
`CommonLeviConstantTermStatement` at the pair of identities. They do not contain
its two integrability assertions, nor its identity at other pairs `g`, which
Waldspurger obtains by replacing `ψ` with `ρ₁(g₁)ρ₂(g₂)ψ`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082):
Proposition VI.4.1 and its proof, printed pp. 306–313 (the integral `X^w` on
pp. 307–310). The weak constant term is defined in III.5 (Lemma III.5.1,
pp. 269–271). Proposition V.1.1 is on p. 289 and Corollary V.2.3 on p. 294. The
constant term along the powers of a cocharacter is the one of I.6.2.
