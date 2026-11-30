# The coefficient formula for the Weil congruence–Lie map

The module `Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationStatement`
states the proposition `WeilCongruence.CongruenceLieEvaluationStatement`, and does not
prove it. Take the congruence model of a multiplicative Weil restriction defined by an
ideal `J`. The proposition says that the congruence–Lie homomorphism of KP Proposition
A.5.19(3) sends a level-`n` point with coefficient `1 + b·j` to the class of `b` times the
tangent vector with ideal coordinate `j`. This is the "`x ↦ x − 1`" description of
Example A.5.21, carried out for the congruence model and an arbitrary ideal `J`.

## Sources

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (KP below).
Locators are printed page / one-based PDF page.

- Proposition A.5.19(3), p. 642 / p. 673: for `2n ≥ m ≥ n > 0` and a flat
  `𝔬`-algebra `R` with `M_R = 𝔪R`, an injective homomorphism
  `G(M_R^n)/G(M_R^m) → (Lie(G) ⊗ M_R^n)/(Lie(G) ⊗ M_R^m)` (A.5.1);
- Remark A.5.20, p. 643 / p. 674: the explicit description of (A.5.1). An element
  `ψ` of `ker(G(R/M_R^m) → G(R/M_R^n))` is written uniquely as `e + δ`, where `e` is the
  identity section and `δ` is an `M_R^n/M_R^m`-valued derivation. The image of `ψ` is
  `δ ∈ Lie(G) ⊗ M_R^n/M_R^m`;
- Example A.5.21, pp. 643–644 / pp. 674–675: for `G = 𝔾_{m,𝔬}`, (A.5.1) is the map
  sending a unit `x` with `x − 1 ∈ M_R^n` to the class of `x − 1`. In the base-ring case
  `R = 𝔬`, the case used here, it is an isomorphism
  `(1 + 𝔪^n)/(1 + 𝔪^m) → 𝔪^n/𝔪^m`: since `𝔬` is local, every `1 + a` with `a ∈ 𝔪^n`
  is a unit, and `m ≤ 2n` makes the product term `a a'` of `(1 + a)(1 + a') − 1` vanish
  in the target. The example is printed for an arbitrary flat `R`, where the map is
  injective but need not be surjective: for `R = 𝔬[t]`, `n = 1` and `m = 2`, the units
  of `R` are constants, so for a uniformizer `π` of `𝔬` the class of `πt` in
  `M_R/M_R^2` is not of the form `x − 1`.

The formula is used to compare two isomorphisms for tori: Proposition B.6.9,
pp. 673–674 / pp. 704–705, the Moy–Prasad isomorphism for weakly induced tori, built in
the induced case `T = Res_{ℓ/k} 𝔾_m` from `1 + x ↦ x`; and Proposition B.10.16,
pp. 694–695 / pp. 725–726, which applies A.5.19(3) and identifies the result with B.6.9
by reducing to Example A.5.21.

## Lean statement

All declarations are in namespace `Langlands.BruhatTits.IntegralModels.WeilCongruence`.
`CongruenceLieEvaluationStatement.{u}` is a `Prop`-valued definition. Its inputs, all in
universe `u`, are:

- a local principal ideal domain `A` (`CommRing`, `IsDomain`, `IsPrincipalIdealRing`,
  `IsLocalRing`) with fraction field `K` (`IsFractionRing A K`). Write `𝔪` for
  `IsLocalRing.maximalIdeal A`;
- a finite free commutative `A`-algebra `C`, an ideal `J` of `C`, a finite commutative
  `K`-algebra `B` and a `K`-algebra equivalence `e : K ⊗[A] C ≃ₐ[K] B`;
- `a : A` with `ha : a ≠ 0` and `hJ : algebraMap A C a ∈ J`. These are exactly the
  hypotheses of `integralModel`, so the statement covers every ideal `J` for which
  the model is defined. Write `M` for `integralModel A K J B e a ha hJ`. It is the model
  of `Res_{B/K} 𝔾_m` whose group is the kernel `group A J` of the first projection
  on the Weil restriction of the pair algebra `pairs A J`;
- positive integers `n m : ℕ+` with `h : n ≤ m` and `hm : (m : ℕ) ≤ 2 * (n : ℕ)`;
- `b : A` with `hb : b ∈ 𝔪 ^ (n : ℕ)`, an element `j : C`, and a tangent vector
  `X : IntegralModel.LieModule M` with `(lieIdealEquiv A J X : C) = j`. Here
  `lieIdealEquiv A J` is the `A`-linear equivalence from the Lie module of
  `group A J` to `J`, so the hypothesis says that `X` is the tangent vector with ideal
  coordinate `j` (in particular `j ∈ J`);
- a level-`n` congruence point `g : M.congruenceSubgroupAt n` whose coefficient is

  ```lean
  (WeilGm.rationalUnitsEquiv K B g.val : B) = 1 + algebraMap A K b • e (1 ⊗ₜ j)
  ```

  `M.congruenceSubgroupAt n` is the image in the generic points of the integral
  sections whose reduction modulo `𝔪^n` is trivial, and `WeilGm.rationalUnitsEquiv K B`
  identifies the `K`-points of `Res_{B/K} 𝔾_m` with `Bˣ`.

The conclusion is

```lean
M.congruenceLieHom (group_smooth A J) h hm g =
  Multiplicative.ofAdd (Submodule.Quotient.mk
    ⟨b • M.lieMap X, Submodule.smul_mem_smul hb ⟨X, rfl⟩⟩)
```

Here `M.congruenceLieHom` is the congruence–Lie homomorphism
`IntegralModel.congruenceLieHom` of the module `Langlands.GroupScheme.IntegralModel.CongruenceLie`.
Its smoothness argument is `group_smooth A J`, the smoothness of `group A J`, which is
the group of `M`. Its target is `M.congruenceLieQuotient n m`, the quotient of
`𝔪^n • M.lieLattice` by `𝔪^m • M.lieLattice` inside the generic Lie algebra. The element
`b • M.lieMap X` lies in `𝔪^n • M.lieLattice` because `b ∈ 𝔪^n` and `M.lieMap X` lies in
`M.lieLattice`, the range of `M.lieMap`. The file raises
`synthInstance.maxHeartbeats` so that this membership proof can be elaborated.

## Why the statement is the source's assertion

**The map.** `congruenceLieHom` is built as in KP's proof of A.5.19(3) and Remark A.5.20.
A level-`n` point is reduced modulo `𝔪^m`, which lands in the kernel of
`M.group(A/𝔪^m) → M.group(A/𝔪^n)`. The ideal `I = 𝔪^n/𝔪^m` of `A/𝔪^m` has square zero
when `m ≤ 2n`. A kernel point `e + δ` is identified with `δ ∈ I ⊗ Lie(M)`, and then with
the Lie-lattice quotient by `i ⊗ X ↦ [i · M.lieMap X]`. This is KP's (A.5.1) for
`R = 𝔬 = A`, where `Lie(G) ⊗ 𝔪^n / Lie(G) ⊗ 𝔪^m` is the quotient of `𝔪^n • Lie(M)` by
`𝔪^m • Lie(M)`. In the Library the kernel identification sends `i ⊗ X` to the point
whose derivation is `i` times the derivation of `X`
(`Lie.SquareZero.kernelTensorAddEquiv_symm_tmul` and `Lie.SquareZero.tangentPoint_derivation`,
in namespace `Langlands.GroupScheme`), which is KP's `e + δ`.

**The coefficient formula.** For `𝔾_m`, Example A.5.21 identifies a point `x ≡ 1` with
the class of `x − 1`. The point `g` has generic coefficient `e(1 ⊗ (1 + b j))`, so in
the coordinate of `C` it is the unit `1 + b j`. In the pair algebra it is the pair
`(1, 1 + b j) = 1 + b · (0, j)`, and `(0, j)` lies in `pairs A J` because `j ∈ J`.
Modulo `𝔪^m` this point is `e + b̄ δ`, where `δ` is the tangent vector with
coefficient `(0, j)`. Under `lieIdealEquiv` that tangent vector is `X`. Its image is
therefore `b̄ ⊗ X`, whose class is `[b • M.lieMap X]`. Writing the coefficient as
`b · (0, j)` in the pair algebra keeps the ideal `J` in the formula. The asserted class
depends only on `b j`: if `b j = b' j'`, then `b • X = b' • X'` because `lieIdealEquiv`
is `A`-linear and injective.

**Relation to the induced-torus case.** For a finite separable extension `ℓ/k` of local
fields, with integers `𝔬 ⊆ 𝔬_ℓ` and ramification degree `e`, take `A = 𝔬`, `C = 𝔬_ℓ`
and, for a nonnegative integer `er`, `J = 𝔪_ℓ^{er}`. The statement then says that the
congruence–Lie map sends a level-`n` point with coefficient `1 + b j` to the class of the
tangent vector whose coordinate in `ℓ` is `b j`. This is the map `1 + x ↦ x` of the
induced case of the proof of Proposition B.6.9, read in the coordinate of `ℓ`. The
comparison in Proposition B.10.16 reduces to this case.

**Scope.** `A` need not be complete or Henselian, and need not be a discrete valuation
ring; it is any local principal ideal domain, and `C` is any finite free commutative
`A`-algebra. The statement only evaluates the map at points whose coefficient has the
given form. It does not assert that every level-`n` point has this form.
