# Covolumes of unitary similitude groups under hermitian twisting

`Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement` is a proposition definition (a
`def` returning `Prop`). This module states it and does not prove it.

Informally: let `B` be a finite-dimensional simple `ℚ`-algebra, `σ` an involution of `B` of the
second kind, and `h` a `σ`-symmetric unit of `B`. Then the unitary similitude groups
`I = GU(B, σ)` and `I' = GU(B, σ_h)`, with `σ_h(x) = h⁻¹ σ(x) h`, have equal covolumes
`vol(A(ℝ)⁰ I(ℚ) \ I(𝔸)) = vol(A(ℝ)⁰ I'(ℚ) \ I'(𝔸))` for compatible Haar measures. Here
`A(ℝ)⁰` is the group of positive real scalars.

This is the case of these groups of the invariance of Tamagawa numbers under inner twisting.
Kottwitz (1988, introduction, p. 629) gives the formula
`τ(G) = |π₀(Z(Ĝ)^Γ)| · |ker¹(F, Z(Ĝ))|⁻¹` for connected reductive groups `G` over a number field
`F` whose simply connected cover of the derived group has no `E₈` factors. Both factors depend
only on `Z(Ĝ)` with its Galois action, which inner forms share; so `τ(G)` is invariant under
inner twisting. The groups of this module have derived groups of type `A`. Weil's conjecture,
on which the formula rests, was proved by Kottwitz (1988) modulo the Hasse principle, and
completed by Chernousov's (1989) proof of the Hasse principle for groups of type `E₈`
(Platonov–Rapinchuk–Rapinchuk, Vol. I, 2nd ed., §5.3, p. 317). Arthur states the invariance
for `vol(G(F) \ G(𝔸)¹)` (Arthur, *An introduction to the trace formula*, p. 163, Remark 1).

## The groups

`B` is a `ℚ`-algebra and `σ : AlgebraInvolution ℚ B` is a `ℚ`-linear anti-automorphism of
order at most two. The Library's similitude points (`Langlands.Shimura.AlgebraInvolution.Points`)
are `σ.Points S = {(g, c) ∈ (S ⊗ B)ˣ × Sˣ : g σ(g) = c}`, the points of
`I = GU(B, σ)` over a commutative `ℚ`-algebra `S`, with multiplier `ν(g, c) = c`.
`σ.FiniteAdelicPoints` is `σ.Points 𝔸_f`. Both carry the Library's topology, coming from the
module topology of `S ⊗ B`.

- `AlgebraInvolution.hermitianTwist σ h hh` is the involution `x ↦ h⁻¹ σ(x) h` for a unit `h`
  with `σ(h) = h` (`hh`). It is again an involution, because `σ(h⁻¹) = h⁻¹`.
- `AlgebraInvolution.IsSecondKind σ` says that `σ` moves some element of the centre
  `Subring.center B`. For a simple `B` the centre is a number field `K`, and the condition says
  that `σ` restricts to an automorphism of order two of `K`.

*Derived*: `I'` is an inner twist of `I`. Over `ℚ̄` there is `d` with
`σ(d) d = h`, and `x ↦ d⁻¹ x d` carries `I` onto `I'`. For each Galois element `t`,
`d · ᵗd⁻¹` is a unitary point of `I`, because `h` is rational.

## The quotient by the positive real scalars

- `AlgebraInvolution.realSlice σ` is the real slice
  `I₁ = {g ∈ σ.Points ℝ : ν(g)² = 1}`, as the kernel of `g ↦ ν(g)²`. It is the subgroup
  `Langlands.Shimura.KottwitzReal.normOne` of the Harris trace formula modules, written with the
  same formula.
- `AlgebraInvolution.realScalarPoint σ r` is the real scalar `r`, a real point of multiplier
  `r²` (`multiplier_realScalarPoint`). It commutes with every real point
  (`realScalarPoint_commute`).
- `AlgebraInvolution.sliceScale σ g` is the positive real number `√|ν(g)|` as a unit. It is
  multiplicative (`sliceScale_mul`) and `sliceScale σ 1 = 1` (`sliceScale_one`).
- `AlgebraInvolution.sliceProjection σ : σ.Points ℝ →* σ.realSlice` is the homomorphism
  `g ↦ √|ν(g)|⁻¹ g`. Its value lies in the slice (`mem_realSlice_scale_inv_mul`). Every real
  point is uniquely a positive scalar times a point of the slice, so `I(ℝ) ≅ ℝ_{>0} × I₁`.
- `AlgebraInvolution.SlicePoints σ` is the product group `I₁ × I(𝔸_f)` with the product
  topology and its Borel σ-algebra. It realizes `A(ℝ)⁰ \ I(𝔸)`.
- `AlgebraInvolution.rationalSlicePoint σ : σ.similitudes →* σ.SlicePoints` sends a rational
  point `γ` to `(√|ν(γ)|⁻¹ γ, γ)`, and `AlgebraInvolution.rationalSliceSubgroup σ` is its
  image, the image of `I(ℚ)`. The slice, the slice product and the image of `I(ℚ)` carry their
  Borel σ-algebras as instances. The finite adelic points get the Borel σ-algebra
  `AlgebraInvolution.finiteAdelicBorel`, installed as a local instance where it is used.

## Compatible measures

The trace form is `Φ(X, Y) = Tr(L_{XY})`, the trace of left multiplication by `XY`. On `B`
the trace is over `ℚ`. On `ℝ ⊗ B` it is over `ℝ`, and it is the scalar extension of the
rational one. For `B` central simple of degree `n` over `K`, `Φ` is `n · Tr_{K/ℚ} ∘ Trd` (`Trd`
the reduced trace). The factor `n` is common to `σ` and `σ_h`.

- `AlgebraInvolution.IsSliceProductHaar σ μ₁ μ_f m`: `μ₁` is a Haar measure on `I₁`, `μ_f` a
  Haar measure on `I(𝔸_f)`, `m` a Haar measure on `I₁ × I(𝔸_f)`, and
  `m(S × T) = μ₁(S) μ_f(T)` for Borel sets `S`, `T`.
- `AlgebraInvolution.realSkew σ` is the real Lie algebra of the slice,
  `{X ∈ ℝ ⊗ B : σ(X) = -X}`.
- `AlgebraInvolution.HasSliceTraceDensity σ μ c` (for finite-dimensional `B`): for every real
  basis `b` of the skew elements, with `d` their dimension,
  `μ(exp(box_ε)) / (2ε)^d → c √|det(Φ(b_i, b_j))|` as `ε → 0⁺`. Here `box_ε` is the set of skew
  `X` whose coordinates in `b` are less than `ε` in absolute value, `exp` is
  `NormedSpace.exp` on `ℝ ⊗ B` with its module topology, and `exp(box_ε)` is read in the slice
  through the underlying unit. Every `exp X` with `X` skew has multiplier `1`, so it lies in the
  slice. The number `c` is the density of `μ` at the identity relative to the self-dual measure
  of the trace form. This is the convention of `Langlands.Shimura.KottwitzReal.HasTraceDensity`,
  written for the slice and the trace of `ℝ ⊗ B`.
- `AlgebraInvolution.lieAlgebra σ` is `𝔤 = {X ∈ B : X + σ(X) ∈ ℚ}`, the Lie algebra of `I`.
- `AlgebraInvolution.IsStableOrder σ Λ`: the subring `Λ` of `B` is finitely generated as an
  abelian group, spans `B` over `ℚ` and is stable under `σ`, so it is a `σ`-stable order.
- `AlgebraInvolution.scaledLattice Λ N` is the lattice `NΛ`, and
  `AlgebraInvolution.congruenceLieLattice σ Λ N` is `L_N = 𝔤 ∩ NΛ`.
- `AlgebraInvolution.finiteAdelicClosure S` is the closure in `𝔸_f ⊗ B` of the image of a
  subset `S` of `B`. For a lattice `L` it is `L̂ = Ẑ ⊗ L`, since `ℤ` is dense in `Ẑ`.
- `AlgebraInvolution.congruencePoints σ Λ N` is the principal congruence subgroup
  `K_N = {g ∈ I(𝔸_f) : g − 1 ∈ NΛ̂ and g⁻¹ − 1 ∈ NΛ̂}`. At a prime `p` not dividing `N`
  its component is `I(ℚ_p) ∩ Λ_pˣ`.
- `AlgebraInvolution.traceGramDet v` is the Gram determinant `det(Φ(v_i, v_j))` of a finite
  family in `B`, a rational number.
- `Langlands.Global.AreTraceCompatible σ σ' m m'` (for finite-dimensional `B` and two
  involutions `σ`, `σ'` of `B`) says that there are `μ₁`, `μ_f`, `μ₁'`, `μ_f'` and `c` such that:
  - `m` is the product of `μ₁` and `μ_f` and `m'` the product of `μ₁'` and `μ_f'`
    (`IsSliceProductHaar`);
  - `μ₁` and `μ₁'` both have density `c` (`HasSliceTraceDensity`);
  - for some `σ`-stable order `Λ` and some `N₀ > 0`, at every `N > 0` divisible by `N₀`, and
    for every `ℤ`-basis `b` of `L_N` and `b'` of `L'_N`,
    `μ_f(K_N)² |det Φ(b)| = μ_f'(K'_N)² |det Φ(b')|`.

The last equation is `μ_f(K_N) vol(L'_N) = μ_f'(K'_N) vol(L_N)`, where `vol` is the self-dual
measure of `ψ_f ∘ Φ` on `𝔤(𝔸_f)` for the standard character `ψ_f`. That measure gives the
completion of a lattice with Gram matrix `M` the volume `∏_p |det M|_p^{1/2} = |det M|^{-1/2}`,
by the product formula.

*Derived*: these conditions express Kottwitz's compatibility of measures on inner forms.

- The Haar measures of `I(ℝ)` whose density at the identity relative to the self-dual measure
  of `Φ` is `c` are compatible across inner forms, because the inner twist `Ad(d⁻¹)` preserves
  `Φ` and so carries the self-dual measure of `Φ` on `𝔤` to that on `𝔤'`. Writing a Haar measure
  of `I(ℝ)` as a fixed Haar measure of `ℝ_{>0}` times one of `I₁`, the density on `𝔤(ℝ)` is the
  density on the skew elements times a factor depending only on `Φ(1, 1) = dim_ℚ B`. The
  reason is that `𝔤(ℝ) = ℝ · 1 ⊕ realSkew` is a `Φ`-orthogonal sum, since `Φ(1, X) = 0` for
  skew `X`.
- The finite condition holds if and only if `μ_f` and `μ'_f` are compatible, that is, if and
  only if they factor as products `⊗_p μ_p` and `⊗_p μ'_p` of local Haar measures that are
  compatible at every `p`. For given factorizations the condition says that the product over `p`
  of the local density ratios is `1`; it does not fix the individual local factors. For `p`
  dividing `N` to a high enough power, the `p`-adic exponential is a volume-preserving bijection
  from the `p`-component of `L_N` onto that of `K_N`. For almost all `p` there is `e ∈ Λ_pˣ`
  with `σ(e) e = h`, and `x ↦ e⁻¹ x e` carries `K_N`, `L_N` at `p` to `K'_N`, `L'_N` at `p`,
  for every `N`, and preserves `Φ`. The remaining primes divide `N₀`. So at every `p` the local
  factor of the two sides differs by the local density ratio.
- The condition does not depend on the order `Λ`. The statement asks for the condition with
  one order.

## The statement

`UnitarySimilitudeInnerTwistCovolumeStatement` quantifies over:

- `B : Type` with `[Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]`;
- an involution `σ : AlgebraInvolution ℚ B` with `σ.IsSecondKind`;
- a unit `h : Bˣ` with `hh : σ h = h`, and `σ_h = σ.hermitianTwist h hh`;
- measures `m` on `σ.SlicePoints` and `m'` on `σ_h.SlicePoints`, and measures `ν`, `ν'` on the
  coset spaces `LeftQuotient σ.rationalSliceSubgroup` and
  `LeftQuotient σ_h.rationalSliceSubgroup`, with their Borel σ-algebras.

If `AreTraceCompatible σ σ_h m m'` holds, and `ν` and `ν'` are quotient measures compatible
with `m`, `m'` and the counting measures on the images of `I(ℚ)` and `I'(ℚ)`
(`Langlands.QuotientIntegration.IsCompatible`, the Weil integration formula), then
`ν(univ) = ν'(univ)`. The total masses are the covolumes
`vol(A(ℝ)⁰ I(ℚ) \ I(𝔸))` and `vol(A(ℝ)⁰ I'(ℚ) \ I'(𝔸))`, for the measures on `I(𝔸)` that
are the products of a fixed Haar measure of `A(ℝ)⁰` with `m` and `m'`.

*Derived*: `I = GU(B, σ)` is connected reductive, and its largest `ℚ`-split central torus is
the group of rational scalars. With the Tamagawa measures, the covolumes are therefore the
Tamagawa numbers `τ(I)` and `τ(I')`. Compatible measures are equal multiples of the
compatible Tamagawa measures. So the statement is equivalent to `τ(I) = τ(I')`, the
invariance recalled above.

## Use

In the Harris similitude group `GU(D, ∗)`, the centralizer of a semisimple rational point `γ`
is `GU(Z_D(γ), ∗)`, with `Z_D(γ)` a central division algebra over the field `K[γ]` generated
by `γ` over the centre `K` of `D`, and `∗` of the second kind on it. For `γ'` stably conjugate
to `γ`, the centralizer of `γ'` is isomorphic over `ℚ` to `GU(Z_D(γ), ∗_h)` for a `∗`-symmetric
unit `h` of `Z_D(γ)`. *Derived*: `γ` and `γ'` have the same minimal polynomial over `K`, and
`K[γ]`, `K[γ']` are fields because `D` is a division algebra, so by Skolem–Noether in `D` there
is `d ∈ Dˣ` with `γ' = d γ d⁻¹`. Then `h = d^∗ d` is a rational `∗`-symmetric unit. From
`ν(γ') = ν(γ)`, that is `γ' γ'^∗ = γ γ^∗`, one gets `γ h⁻¹ γ⁻¹ = h⁻¹`, so `h ∈ Z_D(γ)`; and
`Ad(d⁻¹)`, defined over `ℚ`, carries the centralizer of `γ'` onto `GU(Z_D(γ), ∗_h)`. So the
statement makes the covolumes
`vol(Γ_γ \ C_γ)` of `Langlands.Shimura.KottwitzGlobal.GeometricSide`, for compatible measures,
constant on a stable class.

## Sources

- R. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), 629–646, introduction, p. 629:
  Weil's conjecture for simply connected groups without `E₈` factors, and the formula
  `τ(G) = |π₀(Z(Ĝ)^Γ)| · |ker¹(F, Z(Ĝ))|⁻¹` for connected reductive `G` whose simply connected
  cover of the derived group has no `E₈` factors.
- V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. I,
  2nd ed. (2023), §5.3, pp. 315–321: Tamagawa measures, Weil's conjecture and its proof
  (p. 317).
- J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace Formula,
  and Shimura Varieties* (2005), p. 163, Remark 1: invariance of `vol(G(F) \ G(𝔸)¹)` under inner
  twisting.
- R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §9.6,
  pp. 394–395: the equality `τ(I) = τ(I₀)` for the centralizers in a stable class.
