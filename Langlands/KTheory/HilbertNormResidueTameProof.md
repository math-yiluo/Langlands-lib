# Arithmetic Frobenius and the tame Hilbert formula

The module `Langlands.KTheory.HilbertNormResidueTameProof` proves the theorem

```text
Langlands.KTheory.hilbertNormResidue_tame :
  Langlands.KTheory.HilbertNormResidueTameStatement.{u}
```

for every universe `u`. The target proposition, in the module
`Langlands.KTheory.HilbertNormResidueTameStatement`, says the following. Let
`F : Type u` be a nonarchimedean local field (`[Field F]`, `[ValuativeRel F]`,
`[TopologicalSpace F]`, `[IsNonarchimedeanLocalField F]`), let `n` be positive
(`[NeZero n]`) with `hn : (n : 𝓀[F]) ≠ 0`, let
`hζ : (primitiveRoots n F).Nonempty`, and let `a b : Fˣ`. Then

```text
hilbertNormResidue hζ a b =
  tameResiduePower hn hζ
    ((Units.map (discreteResidueEquiv F).toMonoidHom
      (tameSymbol (discreteLocalValuation F) a b))⁻¹)
```

The theorem adds no hypothesis: nothing restricts the universe, the field, its
valuation relation or topology, the degree `n` beyond `(n : 𝓀[F]) ≠ 0`, or the
characteristic.

Write `q` for the order of the residue field `𝓀[F]` and `v` for the
normalized multiplicative valuation `discreteLocalValuation F`, with values in
`ℤᵐ⁰`. Write `ord x = valuationOrder v x` for the additive order of a field unit
`x`, so that `v x = WithZero.exp (-ord x)`; by definition it is the normalized
order `normalizedUnitOrder F (.ofMul x)`. Let `π` be `localUniformizer F`, a field
unit of additive order one: `ord π = 1`
(`normalizedUnitOrder_localUniformizer`), that is `v π = WithZero.exp (-1)`.
Recall that `tameResiduePower hn hζ z` is the unique `n`-th
root of unity of `F` whose reduction is `z ^ ((q - 1) / n)`
(`rootsOfUnityReduction_tameResiduePower`), and that `n ∣ q - 1`
(`rootDegree_dvd_residueCard_sub_one`).

## Step 1: `n`-th roots of integer units in unramified extensions

The private lemma `exists_unit_pow_in_unramified` shows: for every unit `b` of
the integer ring `𝒪[F]` there is a finite Galois intermediate field `E` of the
separable closure of `F`, unramified over `F` (`ArithmeticUnramified F E`), and
a unit `β` of `𝒪[E]` with `β ^ n = b` in `E`.

Let `b̄` be the residue of `b`. Choose an irreducible factor `Q` of
`X ^ n - C b̄` over `𝓀[F]`, and let `E` be `finiteUnramifiedFieldOfDegree F d`
for `d = deg Q`. Its residue field has degree `d` over `𝓀[F]` (comparison of
the residue cardinalities `localResidue_card` and
`spectralFiniteExtensionResidue_card` with
`finiteUnramifiedFieldOfDegree_finrank`). The finite field `AdjoinRoot Q` also
has degree `d`, so it embeds into `𝓀[E]`
(`FiniteField.nonempty_algHom_of_finrank_dvd`). The image `z` of the root is a
root of `Q`, hence of `X ^ n - C b̄`, so `z ^ n = b̄` and `z ≠ 0`. Lift `z` to
`a ∈ 𝒪[E]` and apply Hensel's lemma
(`ClassFieldTheory.Global.exists_isRoot_of_isAdicComplete`, with the
completeness `isAdicComplete_integer E`) to `g = X ^ n - C b` at `a`: the value
`g(a)` lies in the maximal ideal, and the derivative `n a ^ (n - 1)` has
nonzero residue `n z ^ (n - 1)` because `n` is invertible in `𝓀[F]` (hence in
`𝓀[E]`) and `z ≠ 0`. The root `c` of `g` satisfies `c ^ n = b`, so it is a
unit `β`.

## Step 2: pairs of integer units

The private lemma `hilbertNormResidue_integerUnits` shows
`hilbertNormResidue hζ a b = 1` for integer units `a, b`. Take `E` and `β` of
Step 1 for `b`. By `algebraMap_hilbertNormResidue`, the image of the symbol in
`E` is `σ(β) / β`, where `σ = arithmeticFiniteArtin F E a`. On an unramified
extension `σ` is the arithmetic Frobenius raised to the normalized order of
`a` (`arithmeticFiniteArtin_eq_arithmeticFrobenius_zpow`), and this order is
`0` for an integer unit. So `σ` is the identity and the symbol is `1`.

## Step 3: a uniformizer and an integer unit

The private lemma `hilbertNormResidue_uniformizer_integerUnit` shows, for every
unit `π` of normalized order one and every integer unit `b`,

```text
hilbertNormResidue hζ π b = tameResiduePower hn hζ (unitsToResidue F b).
```

Take `E` and `β` of Step 1 for `b`, and let `ζ` be the symbol. By
`algebraMap_hilbertNormResidue`, `ζ β = σ(β)` with
`σ = arithmeticFiniteArtin F E π`. By `arithmeticFiniteArtin_residue_pow`,
`σ(β)` is an integer `c` of `E` whose residue is `β̄ ^ q`. Reducing
`ζ β = c` gives `ζ̄ β̄ = β̄ ^ q`. Since `q = n · ((q - 1) / n) + 1` and
`β̄ ^ n = b̄`, also `β̄ ^ q = b̄ ^ ((q - 1) / n) β̄`. Cancelling the nonzero
residue `β̄` gives `ζ̄ = b̄ ^ ((q - 1) / n)`, which is the reduction of
`tameResiduePower hn hζ b̄`. Reduction is injective on the `n`-th roots of
unity of `F` (`rootsOfUnityReduction_injective`), so the two roots of unity
are equal.

## Step 4: both sides are Steinberg symbols

In the main theorem both sides are packaged as Steinberg symbols
`F^× × F^× → μ_n(F)` (`SteinbergSymbol F (rootsOfUnity n F)`):

- `s`, the Hilbert symbol. It is multiplicative in each variable by
  `hilbertNormResiduePairing`, and `s a b = 1` when `a + b = 1` by
  `hilbertNormResidue_steinberg` (module
  `Langlands.KTheory.HilbertNormResidueSteinbergProof`).
- `r`, the right side of the formula: the tame Steinberg symbol
  `tameSteinbergSymbol v` (module `Langlands.KTheory.TameResidue`) followed by
  the homomorphism `z ↦ tameResiduePower hn hζ ((transport z)⁻¹)`, where
  `transport` is `Units.map (discreteResidueEquiv F).toMonoidHom`.

## Step 5: the four generating cases

For an integer unit `b`, write `b` also for its image in `Fˣ` (in the valuation
subring of `v` it is a unit, since its normalized order is `0`).

- `(a, b)` with integer units `a, b`: `s a b = 1` by Step 2, and the tame symbol
  of two units of the valuation subring is `1`
  (`tameSymbol_unitGroup_unitGroup`), so `r a b = 1`.
- `(π, b)`: by Milnor's convention the tame symbol is
  `tameSymbol v π b = (tameSymbol v b π)⁻¹ = b̄⁻¹`
  (`tameSymbol_swap`, `tameSymbol_unitGroup_uniformizer`). The transport of
  the residue of `b` to `𝓀[F]` is `unitsToResidue F b`, so
  `r π b = tameResiduePower hn hζ (unitsToResidue F b)`, the value of `s π b`
  in Step 3.
- `(b, π)`: every Steinberg symbol satisfies `w x y · w y x = 1`
  (`SteinbergSymbol.mul_swap`), so `s b π = (s π b)⁻¹ = (r π b)⁻¹ = r b π`.
- `(π, π)`: every Steinberg symbol satisfies `w x (-x) = 1`
  (`SteinbergSymbol.neg_self`). With `-π = (-1) π` and `-1` an integer unit this
  gives `w π π = (w π (-1))⁻¹` for `w = s` and `w = r`, and the case `(π, -1)`
  is the second case.

The laws `SteinbergSymbol.mul_swap` and `SteinbergSymbol.neg_self` are proved
in the module `Langlands.KTheory.MilnorK2Laws`.

## Step 6: all pairs

Every unit `x` of `F` is `u_x π ^ m_x`, with `u_x` the integer unit
`unitPart F x` and `m_x` its normalized order
(`integerUnitsMap_unitPart_mul`). For any Steinberg symbol `w`,
bimultiplicativity (with `map_zpow` in each variable) expands

```text
w a b = w u_a u_b · (w u_a π) ^ m_b · (w π u_b) ^ m_a · ((w π π) ^ m_a) ^ m_b.
```

Applying this to `s` and `r` and using the four cases of Step 5 gives
`s a b = r a b`, which is the target equation.

## Sources

- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971): Lemma 11.5 (printed p. 98) for the tame symbol, the
  residue of Milnor's signed quotient `(-1)^{ord x · ord y} x^{ord y} / y^{ord x}`
  with the additive orders as exponents; Remarks
  15.9–15.10 (printed pp. 151–152) for the norm residue symbol through the
  Kummer pairing and the Frobenius `e ↦ e ^ q` on an unramified extension; the
  identities `c(x, -x) = 1` and `c(x, y) = c(y, x)⁻¹` after Corollary 11.3
  (printed pp. 94–95). Literature ID
  `milnor-1971-introduction-algebraic-k-theory`.
- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren 322 (1999),
  Chapter V, Proposition (3.4) (printed p. 335) and its proof (printed p. 336): for
  `(n, p) = 1`, `(a, b) = ω((-1)^{αβ} b^α / a^β)^{(q-1)/n}` with the
  additive orders `α = ord a`, `β = ord b`, where `ω(u)` is the `(q - 1)`-th
  root of unity congruent to `u`. The quotient `(-1)^{αβ} b^α / a^β` is the
  inverse of Milnor's signed quotient, as in the target, which applies the
  residue power to the inverse of the tame symbol. Literature ID
  `neukirch-1999-algebraic-number-theory`.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §4.1 (printed p. 207),
  which uses Milnor's signed quotient `(-1)^{ord a · ord b} a^{ord b} / b^{ord a}`,
  reduced to the residue field, for the tame extension. Literature ID
  `gan-gao-2018-langlands-weissman-program`.

The Lean proof follows the route of Neukirch's proof of (3.4): reduction by
bimultiplicativity and `(π, -π) = 1` to the case `(π, u)`, and the computation
of that case through the Frobenius of an unramified extension containing an
`n`-th root of `u`. It differs in two points. Neukirch takes the extension
`K(u^{1/n})` and its unramifiedness from his (3.3); the Lean proof builds an
unramified extension containing such a root by Hensel's lemma (Step 1). And
where Neukirch compares two bilinear functions directly, the Lean proof
compares two Steinberg symbols and uses skew symmetry for the case `(u, π)`.
