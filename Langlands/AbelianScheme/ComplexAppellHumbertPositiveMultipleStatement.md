# Positive Appell–Humbert forms have multiples carried by ample line bundles

This module states one proposition,
`ComplexAppellHumbertPositiveMultipleStatement`, and does not prove it. It is the
analytic existence input of `ComplexRiemannFormRealizationReduction`, which
derives `ComplexRiemannFormRealizationStatement` from it and from
`ComplexAppellHumbertWeilStatement`.

Throughout, `A` is an abelian scheme over `Spec ℂ`, `u : ComplexExponential A` is
the actual exponential `exp : ℂ^d → A(ℂ)` with `d = u.dimension`, and
`Λ = u.periodLattice` is its kernel. The notions `ComplexIntegralAlternatingForm`,
`ExponentialCoordinate` and `ExponentialCoordinate.IsAppellHumbert` are those of
`ComplexAppellHumbertStatement`, whose Markdown page explains them.

## Statement

`ComplexAppellHumbertPositiveMultipleStatement` says: for every `A`, `u` and
`F : ComplexIntegralAlternatingForm Λ` with real form `E = F.realForm` such that
`E(i x, x) > 0` for every nonzero `x ∈ ℂ^d`, there exist

- a natural number `N > 0`,
- an ample line bundle `L` on `A` (`L.IsAmple`),
- an integral alternating form `F' : ComplexIntegralAlternatingForm Λ`, a map
  `α : Λ → ℂ` and coordinates `c : ExponentialCoordinate u L` with
  `c.IsAppellHumbert F' α`,

such that `F'.integralForm = N • F.integralForm`.

The hypothesis says that the Hermitian form `H(x, y) = E(i x, y) + i E(x, y)` of
`E` is positive definite, since `H(x, x) = E(i x, x)` for alternating `E`. The
conclusion says that the analytic line bundle of `L` is Mumford's `L(H', α)` for
the Hermitian form `H'` of `F'`, presented through the coordinates `c` of the
algebraic sections of `L` along `exp`, and that `Im H'` agrees on the periods
with `N E`. Since `Λ` spans `ℂ^d` over `ℝ`, `F'.realForm = N E` as well, so `H'`
is `N H`. The statement does not say which `N` occurs. The derivation below gives
`N = 3`.

## Derivation from the source

The statement is derived from D. Mumford, *Abelian Varieties*, §2 and §3, read on
the complex torus `X = ℂ^d / Λ`, which `exp` identifies with `A(ℂ)`.

1. `E` is integral on `Λ`, alternating and `i`-invariant, so `H` is a Hermitian
   form with `Im H = E` integral on `Λ × Λ` (§2, printed p. 19). By the lemma on
   printed p. 20, there is a map `α : Λ → ℂ` with `|α| = 1` and
   `α(l₁ + l₂) = exp(π i E(l₁, l₂)) α(l₁) α(l₂)`. For a `ℤ`-basis `e₁, …, e_{2d}`
   of `Λ` one may take `α(Σ nⱼ eⱼ) = exp(π i Σ_{j < k} nⱼ n_k E(eⱼ, e_k))`.
   This gives the analytic line bundle `L(H, α)` on `X`, the quotient of
   `ℂ × ℂ^d` by `(λ, z) ↦ (e_l(z) λ, z + l)` with
   `e_l(z) = α(l) exp(π H(z, l) + (π / 2) H(l, l))`. Its holomorphic sections are
   the functions `θ` on `ℂ^d` with `θ(z + l) = e_l(z) θ(z)`.
2. By the rule `L(H₁, α₁) ⊗ L(H₂, α₂) ≅ L(H₁ + H₂, α₁ α₂)` (printed p. 20), the
   third tensor power of `L(H, α)` is `L(3H, α³)`. Its factor of automorphy is
   `e_l(z)³`, the canonical factor of `(3H, α³)`.
3. `H` is positive definite. By the Theorem of Lefschetz (§3, printed pp. 29–30,
   proof to p. 33), the holomorphic sections `θ₀, …, θ_m` of `L(H, α)^{⊗3}`
   define an embedding `Θ : X → ℙ^m` as a closed complex submanifold.
4. By the Theorem of Chow (§3, printed p. 33), the image of `Θ` is a closed
   algebraic subvariety `Y` of `ℙ^m`. A holomorphic map between complete
   algebraic varieties is an algebraic morphism (printed pp. 33–34). Applied to
   `Θ : A(ℂ) → Y(ℂ)` and to its holomorphic inverse, this makes `Θ` an
   isomorphism of algebraic varieties `A ≅ Y`. Hence `L = Θ^* O(1)` is a very
   ample, in particular ample, algebraic line bundle on `A`. The analytic line
   bundle of `L` is `L(3H, α³)`, because the pullback of the homogeneous
   coordinate `x_k` is the section `θ_k`.
5. Pulled back along `ℂ^d → X`, the bundle `L(3H, α³)` is trivialized by its
   construction as a quotient of `ℂ × ℂ^d`. The coordinate of a local section is
   then a holomorphic function that transforms by the canonical factor of
   `(3H, α³)`. Restricted to the algebraic sections of `L`, these coordinates
   form an `ExponentialCoordinate u L` that satisfies `IsAppellHumbert F' α³`,
   where `F'` has real form `3E` and integral form `3 • F.integralForm`. Here
   `|α³| = 1`, and `α³` is a semicharacter for `3E`.

The proposition asks only for some positive multiple. This leaves room for proofs
that realize a different power of `L(H, α)`, for instance through another
projective embedding theorem.

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies
in Mathematics 5, Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`. In this scan, PDF page `p` shows the
printed pages `2p − 10` and `2p − 9`.

- §2, printed p. 19 (PDF p. 14): Hermitian forms `H` and the real alternating
  forms `E = Im H` with `E(i x, i y) = E(x, y)`.
- §2, printed p. 20 (PDF p. 15): the lemma on the existence of `α` for given
  `H`, the canonical factor `e_u(z)`, the definition of `L(H, α)`, and the
  isomorphism `L(H₁, α₁) ⊗ L(H₂, α₂) ≅ L(H₁ + H₂, α₁ α₂)`.
- §3, printed pp. 29–33 (PDF pp. 19–21): the Theorem of Lefschetz. If `H` is
  positive definite, the holomorphic sections of `L(H, α)^{⊗n}` embed `X` as a
  closed complex submanifold of a projective space for each `n ≥ 3`. Printed
  p. 30 shows that the products `θ(z − a) θ(z − b) θ(z + a + b)` are sections of
  `L(3H, α³)`.
- §3, printed pp. 33–34 (PDF pp. 21–22): the Theorem of Chow, and the
  consequence that a holomorphic map between complete algebraic varieties is an
  algebraic morphism. Printed p. 35 (PDF p. 22) records the resulting
  corollary that `X` is projective algebraic when such an `H` exists.

The statement is derived from these results. It transports Mumford's complex
torus `V / U` to `ℂ^d / Λ` along the actual exponential `u` and records the
analytic line bundle of `L` through the coordinates of its algebraic sections, as
in `ComplexAppellHumbertStatement`.
