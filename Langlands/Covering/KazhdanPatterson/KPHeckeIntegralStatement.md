# Kazhdan–Patterson's Hecke integral identities `HI(φ, T, ξ)`

`KPHeckeIntegralStatement` states Proposition 5.1 and Corollary 5.4 of Kazhdan and Patterson,
*Towards a generalized Shimura correspondence* (Adv. Math. 60 (1986)), §5. These compare
orbital integrals of a spherical function `φ` on `GL_r(F)` with orbital integrals of its
transfer `t_! φ` on the Kazhdan–Patterson cover `G̃`, at `ξ` on `GL_r(F)` and at `t(ξ)` on
the cover. Proposition 5.1 treats the split torus and every spherical function. Corollary 5.4
treats the unit elements, every torus, and `n` prime to the composite integers `k ≤ r`.

This file states the two results and does not prove them. It also contains the two
definitions the statement uses, `coverOrbitalIntegral` and `KPHeckeIntegralIdentity`.

## Orbital integrals on the cover

`coverOrbitalIntegral σ γ δ ν f` is defined for a group `G`, a central extension of `G` given
by a cocycle `σ`, `γ ∈ G`, `δ` in the extension, a measure `ν` on the coset space
`G_γ \ G` of the centralizer `G_γ = BaseChange.glCentralizer γ`, and a function `f` on the
extension. It is

`∫_{G_γ \ G} f(s(x)⁻¹ δ s(x)) dν(x)`,

where `s = sectionMap σ` and `x` is the representative `Quotient.out` of its coset.
Conjugation by `s(x)` agrees with conjugation by any other lift of `x`, because two lifts
differ by a central element. The integrand does not depend on the representative `x` as long
as `s(c)` commutes with `δ` for every `c ∈ G_γ`. This holds in the one case the statement uses,
`γ = ξ` and `δ = t(ξ)` the star map:

- for `c ∈ G_ξ`, the commutator of `s(c)` and `s(ξ)` lies in `μ_n`, which is central, so
  `s(c) s(ξ)ⁿ s(c)⁻¹ = (ζ s(ξ))ⁿ = s(ξ)ⁿ` for some `ζ ∈ μ_n`;
- the star map multiplies `s(ξ)ⁿ` by elements of `μ_n`: the sign `u(ξ) ∈ {±1}` for even `n`
  and the determinant correction `kpDeterminantStarCorrection`; both are central.

So in the statement `coverOrbitalIntegral` is the orbital integral of `f` at `t(ξ)`, written
over the same space `T \ GL_r(F)`, `T = G_ξ`, as the orbital integral on `GL_r(F)`. This is how
Kazhdan and Patterson write both sides of `HI` (p. 209): two integrals over `T \ G` against one
right-invariant measure `d'_T γ`.

## The identity `HI(φ, T, ξ)`

`KPHeckeIntegralIdentity σ φ φt ξ ξs` takes a function `φ` on `GL_r(F)`, a function `φt` on
the cover defined by `σ` (in the role of `t_! φ`), `ξ ∈ GL_r(F)` with torus `T = G_ξ`, and an
element `ξs` of the cover in the role of `t(ξ)`. It says that for every measure `ν` on
`T \ GL_r(F)` that is regular and invariant under every right translation `rightTranslate`,

`Δ(ξⁿ) · coverOrbitalIntegral σ ξ ξs ν φt = Δ(ξ) · orbitalIntegral ξ ν φ`.

The statement takes `ξs = kpTwistedStarMap hn K H c ξ`.

This is Kazhdan–Patterson's

`HI(φ, T, ξ): Δ(t(ξ)) ∫_{T\G} (t_!φ)(t(ξ)^γ) d'_T(γ) = Δ(ξ) ∫_{T\G} φ(ξ^γ) d'_T(γ)`

(p. 209) with the following identifications.

- `t(ξ)` is the star map `kpTwistedStarMap hn K H c ξ` of the module `KPCharacterLift`:
  `s(ξ)ⁿ` for odd `n`, and `u(ξ) s(ξ)ⁿ` for even `n` (KP 1986, §4, p. 200), multiplied by the
  determinant correction `H(det ξ, det ξ)^{−c n(n−1)/2}`. Kazhdan and Patterson state
  `t(h) = s(hⁿ)` for diagonal `h` (Theorem 4.1 (iii), p. 201), and Proposition 5.1 relies on it
  through Theorem 3.4, whose basis functions are attached to `s(hⁿ)`. Their `u` does not depend
  on `c`, and on the twisted cover `s(h)ⁿ u(h) = s(hⁿ) (det h, −1)₂^c` for even `n`; the
  correction restores Theorem 4.1 (iii). It is trivial for odd `n` or even `c`. Without it,
  Proposition 5.1 would fail by a sign, for example over `ℚ₃` with `n = 2`, `c = 1`, `r = 1`
  and `ξ = 3`, where `s(3)² = −s(9)`. The module `KPCharacterLift` explains the computation.
- `Δ` is the Weyl factor `Δ(g) = |D(g)|_F^{1/2} / |det g|_F^{(r-1)/2}`, with `D(g)` the
  discriminant of the characteristic polynomial (KP 1986, §1, p. 171). For `g` with eigenvalues
  `x₁, …, x_r` both this and `kpWeylDiscriminantFactor g = |∏_{i ≠ j}(1 - xᵢ/xⱼ)|_F^{1/2}`
  equal `∏_{i<j} |xᵢ - xⱼ|_F / |xᵢ xⱼ|_F^{1/2}`. On the cover, `Δ` is read through the
  projection, and `t(ξ)` projects to `ξⁿ`, so `Δ(t(ξ)) = Δ(ξⁿ)`.
- `ξ^γ = γ⁻¹ ξ γ`, as in the Library's `orbitalIntegral`.
- `d'_T` is "a right-invariant measure on `T \ G`". The identity is homogeneous in `ν`, and a
  regular right-invariant measure on `T \ GL_r(F)` is unique up to a scalar. So asking for the
  identity for every such `ν` is the same as asking for it for one of them.

## The data

The setting is that of `KPSphericalHeckeTransferStatement`, with the same names:

- `F` is a nonarchimedean local field (in `Type`, as the star map requires) of characteristic
  zero (`[CharZero F]`, the standing assumption of KP 1986, p. 163) containing a primitive
  `n`-th root of unity, and `|n|_F = 1`.
- `H` is the Hilbert symbol or its inverse, and `c ∈ ℤ`. `G` is the cocycle
  `steinbergKPCocycle … H 0 · determinantTwist H c` of the Kazhdan–Patterson cover.
- `D` is a normalized integral splitting (`IsKPNormalizedIntegralSplitData`), and
  `K* = D.lift.range` is the lift of `K = GL_r(𝒪)`.
- `ε` is a faithful character of `μ_n(F)`. `χ̃` is a character of the centre `Z̃` of the cover
  with `χ̃ ∘ inl = ε` and `χ̃ = 1` on `Z̃ ∩ K*`, and `χ(z) = χ̃(s(zⁿ))`.
- `IsBasis a` and `IsCoverBasis a` are the double coset functions at `diag(a)` and at
  `t(a) = s(diag(a)ⁿ)`, with values `μ(diag a) χ(z)⁻¹` and `μ(diag aⁿ) χ̃(z)⁻¹`. `Hecke` is the
  spherical Hecke algebra `H(G, χ)` and `IsDominant a` says `|a₁|_F ≤ ⋯ ≤ |a_r|_F`.
- `N` is the least common multiple of the composite integers `k ≤ r`, that is, the `k` with
  `1 < k ≤ r` that are not prime. For `r ≤ 3` there are none and `N = 1`.

## The assertion

The statement is a conjunction of two clauses.

1. **Proposition 5.1 (p. 209).** Let `T` be a linear map from functions on `GL_r(F)` to
   functions on the cover with the values of Theorem 3.4: `T` sends `IsBasis a` to
   `IsCoverBasis a` for every dominant `a`. Then for every `φ ∈ Hecke` and every diagonal
   `ξ = diag(a)` with `ξⁿ` regular semisimple, `HI(φ, H, ξ)` holds with `T φ` on the cover.
   The dominant double coset functions span `Hecke` by the Cartan decomposition, so `T` is
   determined on `Hecke`, and `T φ` is `t_! φ`. `KPSphericalHeckeTransferStatement` asserts
   that such a `T` exists.
2. **Corollary 5.4 (p. 211).** If `n` is prime to `N`, then `HI(φ₁, T, ξ)` holds for every
   `ξ` with `ξⁿ` regular semisimple, where `φ₁` is the unit element of `H(G, χ)` and `t_! φ₁`
   the unit element of the genuine spherical Hecke algebra of the cover. In Lean these are
   the functions `IsSphericalCosetFunction K GeneralLinear.scalar χ 1 1` and
   `IsSphericalCosetFunction K* Z̃ χ̃ 1 1`: supported on `K Z` and on `K* Z̃`, with values
   `χ(z)⁻¹` at `k₁ z k₂` and `χ̃(z)⁻¹` at `k₁ z k₂`. These are KP's `φ₁` and `t_! φ₁` (p. 210),
   and they are the double coset functions at `a = 1`, where `μ = 1` and `t(1) = 1`.

"For all `T`, `ξ`" in Corollary 5.4 becomes "for all `ξ` with `ξⁿ` regular semisimple": every
regular semisimple `ξ` lies in exactly one maximal torus, `G_ξ`.

## Choices

- **`ξⁿ` regular semisimple.** Kazhdan and Patterson take `ξ` regular. The statement asks
  for `ξⁿ` regular semisimple, which implies that `ξ` is regular semisimple. It also implies
  `R(ξ) = ∏_{i<j}(xᵢ + xⱼ) ≠ 0`, because `xᵢ + xⱼ = 0` with `n` even forces `xᵢⁿ = xⱼⁿ`, so the
  star map has its intended meaning. When `ξ` is regular but `ξⁿ` is not, `Δ(ξⁿ) = 0`, and
  the integrand on the left is invariant under the centralizer of `ξⁿ`, which is larger than
  `T`. The integral over `T \ G` then diverges in general, so the left side of `HI` has no
  meaning. For example, for `n = 3` and `ξ = diag(1, ζ)` with `ζ` a primitive cube root of
  unity, `t(ξ)` lies in the central subgroup `μ_3` and the integrand is constant on
  `T \ GL_2(F)`.
- **The transfer as a quantified map.** Proposition 5.1 is stated for every linear map with
  the values of Theorem 3.4 on the dominant basis functions, rather than for one fixed map
  `t_!`. These values determine the map on `Hecke`, and only its values on `Hecke` occur.
- **The sign of Corollary 2.2.** The proof of Corollary 5.4 uses Corollary 2.2 of KP 1986.
  The Appendix of Flicker (1996) shows that the derivation of Corollary 2.2 holds only when
  `4 ∤ r`, and corrects the sign in the endoscopic transfer (`BC(E/F, l)`, p. 211) that is
  derived from it. Neither the sign `u` of the star map nor the identity `HI` changes. Under
  the hypothesis of Corollary 5.4 the correction does not arise: if `n` is even and prime to
  `N`, there is no even composite `k ≤ r`, so `r ≤ 3`. Corollary 2.2 is then applied only in
  ranks at most 3, none of which is divisible by 4. For odd `n` the star map has no sign.

## What the statement does not include

- Theorem 5.2 (`HI(φ₁, T, ξ)` for elliptic `T` given the base change identities
  `BC(E_j/F_j, l_j)`), Theorem 5.3 (reduction to elliptic tori of smaller rank), Hypothesis BC
  and Corollary 5.5 are not stated. Corollary 5.4 is their unconditional consequence.
- `HI(φ, T, ξ)` for general spherical `φ` and non-split `T` is not stated. Kazhdan and
  Patterson do not prove it.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Towards a generalized Shimura correspondence*, Adv.
  Math. 60 (1986), no. 2, 161–234. Printed p. 163: `char(F) = 0` and `G̃ = G̃^(c)`. §1,
  printed p. 171: the Weyl factor `Δ`. §3, printed
  pp. 191–194: the Hecke algebras and Theorems 3.3–3.4 (stated in
  `KPSphericalHeckeTransferStatement`). §4, printed p. 200: `t₀(g) = s(g)ⁿ` and
  `t = t₀ · u` for even `n`; printed p. 201: Theorem 4.1 (iii), `t(h) = s(hⁿ)` for diagonal `h`. §5, printed p. 209: `HI(φ, T, ξ)` and Proposition 5.1; printed
  p. 210: the unit elements `φ₁`, `t_! φ₁`; printed p. 211: Theorems 5.2–5.3 and
  Corollary 5.4; printed p. 213: proof of Corollary 5.4. PDF page = printed page − 160.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996),
  no. 2, 507–526, Appendix "On the transfer sign of endo-lifting", printed pp. 520–523:
  the correction to Corollary 2.2 of KP 1986 (printed p. 522). PDF page = printed page − 505.
