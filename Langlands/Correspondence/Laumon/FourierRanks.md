# Ranks, lissity and conductors of the arithmetic Fourier transform

Laumon 1987, Lemme (2.2.1.1), p. 155, and Proposition (2.3.1.1) with its proof and Corollaires
(2.3.1.2)–(2.3.1.3), pp. 158–159, compute the generic rank and the stalk ranks of the Fourier
transform `K' = FTψ(K)` of a complex `K` on the affine line from the local terms of `K` and the
slopes of its local monodromy at `∞`, and say where `K'` is lisse. This module defines the local
monodromy at `∞` and its slope invariants, the points of `A` above rational points of finite
extensions of `k`, and lissity of a complex at a point, and states these results. It does not
prove them.

## Notation and conventions

`k` is a finite field of characteristic `p` and `ℓ ≠ p` a prime. The coefficient field is
`E = PadicAlgCl ℓ`, Mathlib's algebraic closure of `ℚ_ℓ` (not its completion `PadicComplex`).
It is the fixed algebraic closure `Q̄_ℓ` of `ℚ_ℓ` of Laumon (0.1), p. 134. The formalization
uses the corresponding condensed coefficient ring `Λ = Profinite.padicAlgClRingObj ℓ` of the
arithmetic pro-étale category. Its sections over a profinite set `S` are the continuous maps from
`S` to finite subextensions of `E/ℚ_ℓ`. Complexes are objects of `Dᵇc(X)⟦Λ⟧`, the bounded
constructible arithmetic complexes on a scheme `X` over `k`. `A = fourierLine k` is the affine
line `𝔸¹_k` with coordinate `x`. The dual line `A'`, with coordinate `x'`, is the same object
`fourierLine k`, and `boundedConstructibleArithmeticFourier k ℓ ψ` (module `FourierRealization`)
is Laumon's transform `FTψ(K) = Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]` (Laumon (1.2.1.1)) for an additive
character `ψ : k → E`. `fourierFibreKernel k ℓ ψ a` is the restriction of its kernel to the
fibre `A × {a}`, the sheaf `Lψ(ax)` on `A` in degree `0`. Since `A'` is `A`, the end `∞'` of
`A'` is the end `∞` of `fourierLine k`, and the invariants at `∞'` of `K'` are those at `∞`
applied to `K'`.

The local invariants of the module `EulerPoincare` are used throughout. For a closed point `z`
of a curve they are the signed generic rank `r(K) = genericRank`, the signed stalk rank
`r_z(K) = stalkRank`, the signed Swan term `s_z(K) = localSwanTerm` and the total conductor
`a_z(K) = r(K) + s_z(K) − r_z(K) = totalConductor`, all defined by additivity from sheaves as in
Laumon (2.2.1), p. 155. Also used are the compact-support Euler characteristic
`χ_c(X_k̄, K) = compactEulerCharacteristic` and the degree `deg(z) = [k(z) : k]`
(weil-conjectures' `Scheme.Hom.degreeOver`). Following Laumon, ranks and Swan conductors of
complexes are **signed**: a complex `F[1]`, with `F` a sheaf, has rank `−r(F)`. For a shifted
perverse sheaf `K` on a curve, `𝓗⁻¹K = F` is the only cohomology sheaf with nonzero generic
stalk. Write `F_∞` for its local monodromy at `∞`, the module Laumon calls `F_{η_∞}` in
(2.3.1.1). Then the signed invariants below are the negatives of Laumon's unsigned ones for
`F_∞`. The statements are written with the signed invariants so that they hold for every
complex, and the Markdown below gives each in Laumon's unsigned form as well.

Slopes and Swan conductors of `ℓ`-adic Galois representations of `k((1/x))` are those of the
module `Slopes`: `slopeSummand (MonoidHom.id _) V μ` is the slope-`μ` summand `V_μ` of Laumon
(2.1.2.4), and `ladicSwan (MonoidHom.id _) V = Σ_μ μ · dim V_μ` is the Swan conductor of
(2.1.2.5), both for the upper numbering of the absolute Galois group of `k((1/x))`. Sums over
`ℤ` or over slopes are written with `∑ᶠ`, which is `0` when the support is infinite. For a
bounded complex and a finite-dimensional representation the supports are finite.

## Points of higher degree

A closed point `z` of `A` with residue field `k₁` is the image of a rational point `a₁ ∈ k₁` of
`A_{k₁}` under the base change map `A_{k₁} → A` (`fourierLineBaseChange k k₁`). The geometric
stalks of `K` at `z` are those of the pullback `K_{k₁}` at `a₁`. By proper base change and the
compatibility of `FTψ` with the base change `k ⊂ k₁` and the character `ψ ∘ Tr_{k₁/k}`, the
geometric stalk of `FTψ(K)` at `z` is `RΓ_c(A_k̄, K ⊗ Lψ(a₁x))[1]`, where `Lψ(a₁x)` is the sheaf
`Lψ∘Tr(a₁x)` on `A_{k₁}`. The statements below therefore express the invariants of `K'` at `z`
by computations over `k₁` with the character `ψ ∘ Tr_{k₁/k}`. They quantify over every finite
extension `k₁` and every `a₁ ∈ k₁`; when `k₁` is larger than the residue field of `z`, the
geometric invariants are unchanged.

## Definitions

- `fourierLine_isIntegral` is the instance that `fourierLine k` is integral, inherited from the
  affine line.
- `infinityEndSheaf k ℓ K n` is the pullback of the `n`-th cohomology sheaf
  `curveCohomologySheaf ℓ A K n` (module `EulerPoincare`) along
  `puncturedEndToLine k .infinity`. This map goes from the punctured henselian trait
  `puncturedEnd k .infinity` at `∞`, whose function field `endField k` is the separable closure
  of `k(1/x)` in `k((1/x))`, to `A`.
- `infinityMonodromy k ℓ K n` is the local monodromy `(𝓗ⁿK)_{η_∞}` at `∞`, as a
  finite-dimensional representation of `Gal(k((1/x))^sep/k((1/x)))`. It is the monodromy
  `fieldMonodromyRepresentation` of the lisse sheaf `infinityEndSheaf k ℓ K n` on the punctured
  trait. It is restricted along `completionRestriction k` from the Galois group of the end
  field to that of its completion, as in Katz (1986), (1.4.8), and the module `Completion`. The
  monodromy needs the pullback to be lisse, so the definition takes the zero representation
  when it is not. `InfinityEndLisseStatement` states that it always is.
- `infinitySlopeRank k ℓ K I` is the signed rank of the part with slopes in `I ⊂ ℝ`,
  `r_I(K) = Σ_n (−1)ⁿ Σ_{μ ∈ I} dim ((𝓗ⁿK)_{η_∞})_μ`.
- `infinitySlopeSwan k ℓ K I` is the signed Swan conductor of that part,
  `s_I(K) = Σ_n (−1)ⁿ Σ_{μ ∈ I} μ · dim ((𝓗ⁿK)_{η_∞})_μ`.
- `infinitySwan k ℓ K` is the signed Swan conductor at `∞`,
  `s_∞(K) = Σ_n (−1)ⁿ s((𝓗ⁿK)_{η_∞})`. It is the term `s_∞` of the compactification `A ⊂ ℙ¹`
  that enters the Grothendieck–Ogg–Shafarevich formula.
- `infinityTwistedMonodromy k ℓ K n ψ a` is the tensor product
  `(𝓗ⁿK)_{η_∞} ⊗ Lψ(ax)_{η_∞}` of the local monodromy of `𝓗ⁿK` with that of the kernel line
  `fourierFibreKernel k ℓ ψ a`.
- `slopeOneTwistedSubspace k ℓ K n ψ a` is its subrepresentation
  `((𝓗ⁿK)_{η_∞})_1 ⊗ Lψ(ax)_{η_∞}`, the image of the slope-one summand tensored with the line.
- `slopeOneTwistedSwan k ℓ K ψ a` is the signed Swan conductor
  `Σ_n (−1)ⁿ s(((𝓗ⁿK)_{η_∞})_1 ⊗ Lψ(ax)_{η_∞})`. The slope-`μ` part of the twisted subspace is its
  intersection with the slope-`μ` summand of the whole twisted module. The subspace is a
  Galois-stable direct summand, so this intersection is the slope-`μ` summand of the subspace
  itself. The same device is used in `SwanOneTensorStatement` of the module `SlopeCalculus`.
  For a shifted perverse sheaf `K` with `𝓗⁻¹K = F`, the value is `−s((F_∞)_1 ⊗ Lψ(ax)_∞)`.
- `fourierPoint k a` is the closed point of `A` given by `a ∈ k`, the image of the rational point
  `rationalPointHom k a`.
- `fourierBaseChangePoint k k₁ a₁` is the point of `A` under the rational point `a₁` of
  `A_{k₁}`, for a field extension `k ⊂ k₁`: the image of `fourierPoint k₁ a₁` under the base
  change map `A_{k₁} → A`. It is a closed point of `A` when `a₁` is algebraic over `k`. This holds
  in every statement below, where `k₁` is a finite field. For `a₁` transcendental over `k`, for
  example `k₁ = k(t)` and `a₁ = t`, the image is the generic point of `A`.
- `traceCharacter k ψ k₁` is the additive character `ψ ∘ Tr_{k₁/k}` of `k₁`.
- `fourierBaseChange k ℓ k₁ K` is the pullback `K_{k₁}` of `K` to `A_{k₁}` (`schemeUpperStar`
  along `fourierLineBaseChange k k₁`).
- `IsLisseAtPoint ℓ X K z` is Laumon's "`K` est lisse en `z`": there is an open neighbourhood `U`
  of `z` on which every cohomology sheaf of `K` is lisse.
- `zeroExtendedShift k ℓ F` is the complex `j_!F[1]` on `A`, for a lisse sheaf `F` on
  `𝔾_m = A − {0}` (`gmOpen k`) and `j : 𝔾_m → A`. It is the shift by `1` of
  `zeroExtendedLisse k ℓ A (gmOpen k) F` of the module `EulerPoincare`.

## Statements

### `InfinityEndLisseStatement`

For every bounded constructible complex `K` on `A` and every `n`, the pullback of `𝓗ⁿK` to the
punctured henselian trait at `∞` is lisse. The punctured trait is the spectrum of a field, and a
constructible sheaf on the spectrum of a field is lisse. This statement is not a row of
Laumon. It says that the `if` in `infinityMonodromy` always takes its first branch, so the slope
invariants above are those of the actual local monodromy.

### `FourierStalkEulerCharacteristicStatement` (Laumon (2.3.1.1), proof, pp. 158–159)

Let `K` be a complex on `A` and `K' = FTψ(K)`. By proper base change, the geometric stalk of
`K'` at a point `a` is `RΓ_c(A_k̄, K ⊗ Lψ(ax))[1]`, so its signed rank is minus the Euler
characteristic. The statement has three parts:

1. `r_a(K') = −χ_c(A_k̄, K ⊗ Lψ(ax))` at the closed point `a ∈ k`.
2. `r_{0'}(K') = −χ_c(A_k̄, K)` at the origin, where the kernel is constant. This is the case
   `a = 0` of the first part with `Lψ(0·x)` replaced by the constant sheaf.
3. `r_z(K') = −χ_c(A_k̄, K_{k₁} ⊗ Lψ∘Tr(a₁x))` at the closed point `z` under a rational point `a₁`
   of `A'_{k₁}`, for every finite extension `k₁` of `k`.

The first two parts are the cases needed most often. They are stated separately because the
pullback along the identity extension is not definitionally `K`. The stalk ranks are those of
the Weil realization (`stalkRank`). Laumon uses this identity, for rational points, in the proof
of (2.3.1.1), p. 158, before applying the Grothendieck–Ogg–Shafarevich formula.

### `CurvePerverseLissityStatement` (Laumon, Lemme (2.2.1.1), p. 155)

Let `X` be a smooth, separated, integral curve of finite type over `k`, and `K` a complex on `X`
whose Weil realization is perverse (weil-conjectures' `WeilComplex.IsCurvePerverse`: `𝓗ⁱK = 0`
for `i ∉ {−1, 0}`, `𝓗⁰K` of finite support and `𝓗⁻¹K` without nonzero subsheaf of finite
support). For every closed point `z`,

`a_z(K) ≤ r(K) − r_z(K) ≤ 0`,

and the following are equivalent:

- (i) the stalk of `𝓗⁰K` at `z` vanishes, and `𝓗⁻¹K` is lisse on a neighbourhood of `z`;
- (ii) `a_z(K) = 0`;
- (iii) `r_z(K) = r(K)`;
- (iv) `K` is lisse at `z` (`IsLisseAtPoint`).

Laumon states (i)–(iii). Condition (iv) is equivalent to (i) because `𝓗⁰K` has finite support:
if it vanishes at `z`, it vanishes on a neighbourhood of `z`. It is added because Corollaire
(2.3.1.2) is phrased with the open set where `K'` is lisse. The equivalences are stated as
`(i) ↔ (ii)`, `(ii) ↔ (iii)` and `(iv) ↔ (ii)`.

### `FourierLocalRankStatement` (Laumon, Proposition (2.3.1.1) and its proof, pp. 158–159)

Let `ψ ≠ 1`, let `K` be a complex on `A` whose Weil realization is perverse, let `K' = FTψ(K)`,
and let `Σ_x deg(x) a_x(K)` be the sum over the closed points of `A`, as a `∑ᶠ` over the closed
points. With `F_∞ = (𝓗⁻¹K)_{η_∞}` and `F'_∞ = (𝓗⁻¹K')_{η_∞'}`, Laumon's formulas in unsigned
form are:

- (proof, p. 159) `r_{s'}(K') = −r(K) + Σ_x deg(x) a_x(K) − s(F_∞ ⊗ Lψ(xs')_∞)`;
- (i) `r(K') = Σ_x deg(x) a_x(K) + r((F_∞)_{]1,∞[}) − s((F_∞)_{]1,∞[})`;
- (ii) for `s' ≠ 0'`, `r_{s'}(K') = r(K') + r((F_∞)_1) − s((F_∞)_1 ⊗ Lψ(xs')_∞)`;
- (iii) `r_{0'}(K') = r(K') + r((F_∞)_{[0,1[}) − s((F_∞)_{[0,1[})`;
- (i)' `r(K) = Σ_{x'} deg(x') a_{x'}(K') + r((F'_∞)_{]1,∞[}) − s((F'_∞)_{]1,∞[})`;
- (ii)' for `s ≠ 0`, `r_s(K) = r(K) + r((F'_∞)_1) − s((F'_∞)_1 ⊗ Lψ(−s x')_∞')`;
- (iii)' `r_0(K) = r(K) + r((F'_∞)_{[0,1[}) − s((F'_∞)_{[0,1[})`.

The Lean statement writes them with the signed invariants: `r_I(K) = −r((F_∞)_I)`,
`s_I(K) = −s((F_∞)_I)`, `s_∞(K ⊗ Lψ(xs')) = −s(F_∞ ⊗ Lψ(xs')_∞)`, and
`slopeOneTwistedSwan = −s((F_∞)_1 ⊗ Lψ(xs')_∞)`. For example, (i) reads
`r(K') = Σ_x deg(x) a_x(K) − r_{]1,∞[}(K) + s_{]1,∞[}(K)`. The points are handled as above:

- the first formula and (ii) are stated at the closed point `z` of `A'` under `a₁ ∈ k₁`, with
  `K_{k₁}`, the character `ψ ∘ Tr_{k₁/k}` and the slopes computed over `k₁((1/x))`;
- (ii)' is stated likewise at the closed point of `A` under `a₁ ≠ 0`, with `K'_{k₁}`;
- (iii) and (iii)' are stated at the rational origin.

**The twist in (ii)'.** Laumon prints (ii)' with the twist `Lψ(s.x')`. The formulas (i)'–(iii)'
are deduced from (i)–(iii) by the involutivity `FTψ(FTψ(K)) ≅ (−1)^*K(−1)` of (1.3.2.3). Applying
(ii) to `K'` therefore computes the stalk of `K` at `−s'`, so the correct twist at the point `s`
is `Lψ(−s x')`. A check: for `K = δ_s` with `s ≠ 0`, `K' = Lψ(sx')[1]` is lisse of slope `1` at
`∞'`. The twisted Swan conductor `s(Lψ(sx') ⊗ Lψ(bx'))` is `0` exactly when `b = −s`, and the
formula then gives `r_s(δ_s) = 1` only with the twist `b = −s`. The Lean statement uses
`−a₁`.

The slope interval `[0,1[` in (iii) may be replaced by `[0,1]`, since `s(V_1) = r(V_1)`. Laumon's
proof of (i) uses that `s((F_∞)_1 ⊗ Lψ(xs')_∞) = r((F_∞)_1)` for almost all `s'`. The perversity
of `K'` (weil-conjectures' `isCurvePerverse_fourierTransform_obj_iff`) is not a hypothesis of
the primed formulas.

### `FourierLissityAtFinitePointsStatement` (Laumon, Corollaire (2.3.1.2), p. 159)

Let `ψ ≠ 1`, let `K` be a complex on `A` whose Weil realization is perverse, let `K' = FTψ(K)`,
and let `V = (𝓗⁻¹K)_{η_∞}`.

- At the closed point `z` under a rational point `a₁ ≠ 0` of `A'_{k₁}`, with `V_1` the slope-one
  part over `k₁((1/x))`: `K'` is lisse at `z` if and only if `V_1 = 0` or there is
  `ε ∈ [0, 1/r(V_1)[` with `(V_1 ⊗ Lψ∘Tr(a₁x)_∞)^{G^{1−ε}} = 0`. Here `G^{1−ε}` is the upper
  ramification subgroup of the absolute Galois group of `k₁((1/x))`
  (`localAbsoluteUpperRamificationGroup`).
- At the origin: `K'` is lisse at `0'` if and only if `V_{[0,1[} = 0`.

Laumon's condition a) is the case `V_1 ≠ 0`. When `V_1 = 0`, his interval `[0, 1/r(V_1)[` is to
be read as nonempty, and the Lean statement makes this case a separate disjunct. Laumon phrases
the corollary as a description of the open set `U'` where `K'` is lisse. Here it is a criterion
at each closed point.

### `FourierZeroExtensionRanksStatement` (Laumon, Corollaire (2.3.1.3), p. 159, for `K = j_!F[1]`)

Let `ψ ≠ 1`, `F` a lisse sheaf on `𝔾_m`, `K = j_!F[1]`, and `M = FTψ(K)[−1]` the unshifted
transform. Write `r(F) = lisseRank`, `s_0(F) = lissePointSwan` at the origin (module
`EulerPoincare`), and `s_∞(F) = s(F_∞)` with `F_∞ = (𝓗⁻¹K)_{η_∞}`, the local monodromy of `F`
at `∞`. "`M` is lisse on `W`" means that every cohomology sheaf of `M` restricted to `W` is lisse
and vanishes outside degree `0`.

1. If all slopes of `F_∞` are `< 1`, then `M` is lisse on `A' − {0'}`, `r(M) = r(F) + s_0(F)`,
   and the signed stalk rank is `r_{0'}(M) = s_0(F) + s_∞(F)`.
2. If `F` is tame at `∞` (`IsTameLisseAt k ℓ .infinity F`), then `M` is lisse on `A' − {0'}` of
   rank `r(F) + s_0(F)` and `r_{0'}(M) = s_0(F)`.
3. If `F` is tame at `0` and all slopes of `F_∞` are `< 1`, then `M` is lisse on `A' − {0'}`,
   `r(M) = r(F)` and `r_{0'}(M) = s_∞(F)`.
4. If all slopes of `F_∞` are `> 1`, then `M` is lisse on all of `A'` and
   `r(M) = s_0(F) + s_∞(F)`.
5. If `F` is tame at `0` and all slopes of `F_∞` are `> 1`, then every cohomology sheaf of `M`
   is lisse on `A'` and `r(M) = s_∞(F)`.

Laumon states (2.3.1.3), p. 159, for every perverse `K`, with `F = 𝓗⁻¹K` on the open set where
`K` is lisse and `r(F_∞)`, `s(F_∞)` the unsigned rank and Swan conductor of its local monodromy
at `∞`:

- (i) if `F_∞` is nonzero and purely of slopes `< 1`, then `U' = A' − {0'}`,
  `r(K') = Σ_x deg(x) a_x(K)` and, as printed, `r_{0'}(K') = r(K) + r(F_∞) − s(F_∞)`;
- (ii) if `F_∞` is purely of slopes `> 1`, then `U' = A'` and
  `r(K') = −r(K) + Σ_x deg(x) a_x(K) − s(F_∞)`.

The first term `r(K)` of the printed origin formula in (i) is a misprint for `r(K')`. Formula
(iii) of (2.3.1.1), p. 158, is `r_{0'}(K') = r(K') + r((F_∞)_{[0,1[}) − s((F_∞)_{[0,1[})`, and
when all slopes are `< 1` the part `(F_∞)_{[0,1[}` is all of `F_∞`. This gives

`r_{0'}(K') = r(K') + r(F_∞) − s(F_∞)`.

The first formula of the proof of (2.3.1.1), p. 159, at `s' = 0'` confirms it:
`r_{0'}(K') = −r(K) + Σ_x deg(x) a_x(K) − s(F_∞)`, where `Σ_x deg(x) a_x(K) = r(K')` by (i) and
`−r(K) = r(F_∞)`. The printed form would give `r_{0'}(K') = −s(F_∞)`, because
`r(K) + r(F_∞) = 0`. The statement here uses the corrected form.

For `K = j_!F[1]`, the only point with nonzero `a_x` is the origin, where
`a_0(K) = −r(F) − s_0(F)` (`r(K) = −r(F)`, `r_0(K) = 0`, `s_0(K) = −s_0(F)`). The corrected (i)
gives `r(K') = −r(F) − s_0(F)` and `r_{0'}(K') = r(K') + r(F) − s_∞(F) = −s_0(F) − s_∞(F)`, and
(ii) gives `r(K') = r(F) − r(F) − s_0(F) − s_∞(F) = −s_0(F) − s_∞(F)`. The shift `M = K'[−1]`
changes the signs of all ranks, which gives `r(M) = r(F) + s_0(F)` and
`r_{0'}(M) = s_0(F) + s_∞(F)` in case 1, and `r(M) = s_0(F) + s_∞(F)` in case 4. With the printed
`r(K)` the origin rank in case 1 would be `r_{0'}(M) = s_∞(F)`, without the term `s_0(F)`.
Cases 1 and 4 are thus Laumon's (i), corrected, and (ii) for this `K`, and cases
2, 3 and 5 are their specializations (tame at `∞`: slopes `0`, `s_∞(F) = 0`; tame at `0`:
`s_0(F) = 0`). The hypothesis that `F_∞` is nonzero is dropped, because only lissity on
`A' − {0'}` is asserted, not that `A' − {0'}` is the whole lisse locus. The Grothendieck–Ogg–
Shafarevich formula gives the same values independently: for `F` tame at `∞`,
`χ_c(𝔾_m,k̄, F) = −s_0(F)`, which is `−r_{0'}(M)` by `FourierStalkEulerCharacteristicStatement`.
This check distinguishes the two forms when `s_0(F) ≠ 0`: the printed one would give
`r_{0'}(M) = 0`.

## Correspondence with the design note

The rows `FourierRanks` of §4.2 of
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md` correspond to this module as
follows:

- the first row is `FourierStalkEulerCharacteristicStatement`;
- the second row is `CurvePerverseLissityStatement`, `FourierLocalRankStatement`,
  `FourierLissityAtFinitePointsStatement` and `FourierZeroExtensionRanksStatement`.

The definitions above and `InfinityEndLisseStatement` support these statements: the slope
invariants at `∞`, the points of higher degree and lissity at a point. The "version tame at `0`"
of the second row is cases 3 and 5 of `FourierZeroExtensionRanksStatement`.

## Dependencies

All declarations of this module depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound` under `#print axioms`. The lists below are every declaration outside Mathlib that
occurs in the elaborated types and values of the module's declarations, including the instances
and auxiliary proof terms that elaboration inserts (for example the monoidal structure behind
`K ⊗ L` and the categories behind `Dᵇc(X)⟦Λ⟧`). The two `attribute [-instance]` lines only switch
off the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` locally. They do not occur in any
term. Mathlib supplies `PadicAlgCl`, `LaurentSeries`, `SeparableClosure`, `shiftFunctor`,
`Representation.tprod` and the scheme-theoretic classes.

**Library declarations.** All of them depend only on `propext`, `Classical.choice` and
`Quot.sound`, except `Langlands.fixedVectors` (only `propext` and `Quot.sound`) and the
constructors `FourierEnd.zero` and `FourierEnd.infinity` (no axioms). The names from the
modules `Langlands.Correspondence.Laumon.*` are in the namespace `Langlands.Henniart.Laumon`.
`fixedVectors` and the `FiniteRepresentation` names are in `Langlands`. The other names are
written in full.

- `Langlands.Correspondence.Laumon.EulerPoincare`: `curveCohomologySheaf`, `genericRank`,
  `stalkDimension`, `stalkRank`, `totalConductor`, `compactEulerCharacteristic`,
  `lissePointSwan`, `lisseRank`, `zeroExtendedLisse`.
- `Langlands.Correspondence.Laumon.FourierRealization`: `fourierLine`, `fourierFibreKernel`,
  `boundedConstructibleArithmeticFourier`, `fourierLineBaseChange`, `rationalPointHom`,
  `schemeUpperStar`, `weilRealization`, and the instances
  `instIsSeparatedHomSchemeFourierLine`, `instLocallyOfFiniteTypeHomSchemeFourierLine`,
  `instQuasiCompactHomSchemeFourierLine`.
- `Langlands.Correspondence.Laumon.Traits`: `FourierEnd.zero`, `FourierEnd.infinity`,
  `puncturedEnd`, `puncturedEndToLine`, `endField`, `endGenericClosure`,
  `laurentSeriesRatFuncAlgebra`.
- `Langlands.Correspondence.Laumon.Completion`: `completionRestriction`,
  `endGenericClosure_isSepClosure`.
- `Langlands.Correspondence.Laumon.FieldMonodromy`: `fieldMonodromyRepresentation`.
- `Langlands.Correspondence.Laumon.Slopes`: `slopeSummand`, `ladicSwan`.
- `Langlands.Correspondence.Laumon.TameCovers`: `gmOpen`, `IsTameLisseAt`, `gmOpen_isIntegral`,
  `gmOpen_nonempty`.
- `Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute`:
  `Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup`.
- `Langlands.LocalField.LaurentSeries`: `Langlands.LocalField.Laurent.localField`,
  `Langlands.LocalField.Laurent.valuativeRel`.
- `Langlands.Representation.Smooth.Definitions`: `fixedVectors`.
- `Langlands.Weil.Representation.Basic`: `FiniteRepresentation`, `FiniteRepresentation.of`,
  `FiniteRepresentation.representation`, `FiniteRepresentation.instAddCommGroupVObjRepFinite`.
- `Langlands.Weil.Representation.Restriction`: `FiniteRepresentation.restrict`.

**Weil-conjectures declarations.** Every one of them depends only on `propext`,
`Classical.choice` and `Quot.sound` under `#print axioms`. Each line gives a module, with the
prefix `WeilConjectures.` omitted, and the declarations of that module that occur. A name
beginning with `ProEtale.`, `WeilComplex`, `WeilCoefficients`, `Scheme.`, `affineLine` or
`instCategoryWeilComplex` is in the namespace `AlgebraicGeometry`. The other names are written in
full.

- `SixFunctors.ProEtale.Adic.Module`: `ProEtale.AdicSheaf`, its auxiliary
  `ProEtale.AdicSheaf._proof_1`, and `ProEtale.adicUpperStar` (the notation `(g)^*ᵃ[ℓ]`).
- `SixFunctors.ProEtale.Adic.Constructible`: `ProEtale.IsAdicLisseSheaf`.
- `SixFunctors.ProEtale.Adic.LisseMonodromy`: `ProEtale.LisseSheaf`.
- `SixFunctors.ProEtale.Adic.FiniteEtaleLisse`: `ProEtale.adicLisseSheaf`.
- `SixFunctors.ProEtale.Adic.ConstantSheaf`: `ProEtale.adicConstantSheaf`, `WeilCoefficients`.
- `SixFunctors.ProEtale.Adic.Ring`: `ProEtale.adicConstantSheaf.monObj`.
- `SixFunctors.ProEtale.ModuleObject.Basic`: `ProEtale.condensedRingObj`,
  `ProEtale.upperStarFromPoint`, `ProEtale.laxBraided_upperStarFromPoint`,
  `ProEtale.pointLowerStar._proof_1`.
- `ConstructibleSheaf.ProEtaleModule.DerivedCategory`: `ProEtale.BoundedConstructible` and
  `ProEtale.boundedConstructible` (the notation `Dᵇc(X)⟦Λ⟧`).
- `CategoryTheory.RingObjects.Condensed.EllAdic`: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `Profinite.padicIntegersRingObj._proof_1`, `Profinite.padicIntegersRingObj._proof_2`.
- `DeligneLaumon.AffineLine.Perverse`: `WeilComplex.IsCurvePerverse`.
- `WeilSheaf.Category`: `WeilComplex`, `instCategoryWeilComplex`.
- `ZetaFunction`: `Scheme.finitePoints`.
- `ZetaSeries`: `Scheme.Hom.degreeOver`.
- `Mathlib.AlgebraicGeometry.AffineSpace`: `affineLine`.
- `AlgebraicGeometry.InternalSectionTotalComparison`:
  `ProEtale.ModuleObjectRingedComparison.coefficientMonoid`.
- `AlgebraicGeometry.SectionRepresentativeTensorArrow`:
  `ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal`.
- `CategoryTheory.GrothendieckAbelian.HasDerivedCategory`:
  `HasDerivedCategory.ofIsGrothendieckAbelian`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.Defs`: `ProEtale.sheafMonoidalCategory`,
  `ProEtale.sheafBraidedCategory`, `ProEtale.sheafSymmetricCategory`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` with its
  auxiliaries `._proof_1` and `._proof_2`, and
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits`: `ProEtale.sheafMonoidalClosed`.
- `CategoryTheory.InternalSectionTensorComparison`:
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`.
- `CategoryTheory.ModuleObjects.DerivedCategory`: `CategoryTheory.Mod.derivedMonoidalCategory`.
- `CategoryTheory.Monoidal.Mod.Abelian`: `CategoryTheory.Mod.instAbelian`.
- `CategoryTheory.RingObjects.Ab`: `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`.
- `CategoryTheory.RingObjects.RingPresheaf`: `CategoryTheory.Sheaf.monObj_sheafCompose_obj`.
- `FromJoel.CategoryTheory.Abelian.Flat.Basic`:
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`.

The discussion of `FourierLocalRankStatement` also cites
`AlgebraicGeometry.isCurvePerverse_fourierTransform_obj_iff` (module
`WeilConjectures.DeligneLaumon.AffineLine.Perverse`). No declaration of this module uses it, and
it too depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.2.1) and Lemme (2.2.1.1), p. 155;
  Proposition (2.3.1.1), p. 158, and its proof, pp. 158–159; Corollaires (2.3.1.2) and
  (2.3.1.3), p. 159; involutivity (1.3.2.3).
- N. M. Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
  Fourier (Grenoble) 36 (1986), no. 4, 69–106: (1.4.8), pp. 81–82, for the comparison of the
  Galois groups of the henselian and the complete punctured trait.
