# The tame residue homomorphism on Milnor K₂

The module `Langlands.KTheory.TameResidue` works in the namespace
`Langlands.KTheory`. Let `v : Valuation F ℤᵐ⁰` be a valuation on a field `F`.
Write `A` for `v.valuationSubring` and `κ` for `IsLocalRing.ResidueField A`.
The module `Langlands.KTheory.TameSymbol` defines the additive order
\(r=\operatorname{ord}_v(a)\), `valuationOrder v a`, for `a : Fˣ`. It also defines
the tame pairing `tameSymbol v a b : κˣ`. This is the reduction of the
valuation-ring unit \((-1)^{rs}a^sb^{-r}\), where \(s=\operatorname{ord}_v(b)\).
Because \(\operatorname{ord}_v(a)=-\log v(a)\), the condition `v a < 1` in
multiplicative notation means that \(a\) has positive order.

The module has no hypothesis on `F` or `v` beyond these. It does not use a
uniformizer, and `v` need not be surjective onto `ℤᵐ⁰`. The residue
characteristic may be two.

## Declarations

- `tameSymbol_mul_left` and `tameSymbol_mul_right` state that `tameSymbol v` is
  multiplicative in each argument.
- `tameSymbol_swap` states `tameSymbol v b a = (tameSymbol v a b)⁻¹`.
- `tameSymbol_principalUnit_left` states that `tameSymbol v a b = 1` when
  `v (a - 1) < 1`.
- `tameSymbol_of_add_eq_one` is the complementary-pair law: `tameSymbol v a b = 1`
  for units `a, b` with `a + b = 1` in `F`.
- `tameSteinbergSymbol v : SteinbergSymbol F κˣ` is the Steinberg symbol whose
  function is `tameSymbol v`; `tameSteinbergSymbol_apply` records this. Its two
  multiplication fields are `tameSymbol_mul_left` and `tameSymbol_mul_right`, and
  its Steinberg field is `tameSymbol_of_add_eq_one`.
- `MilnorK2.tameResidue v : MilnorK2 F →* κˣ` is
  `MilnorK2.lift (tameSteinbergSymbol v)`, the homomorphism from symbolic Milnor
  K₂ induced by this Steinberg symbol.
- `MilnorK2.tameResidue_symbol` states that `MilnorK2.tameResidue v` sends the
  generator `MilnorK2.symbol F a b` to `tameSymbol v a b`.
- `MilnorK2.tameResidue_symbol_unitGroup_uniformizer` gives the orientation. For
  `u : A.unitGroup` and `π : Fˣ` with `valuationOrder v π = 1`, the generator
  \(\{u,\pi\}\) is sent to the reduction
  `A.unitGroupToResidueFieldUnits u` of `u`.

## Proofs

**Multiplication laws.** The value `tameSymbol v a b` is
`A.unitGroupToResidueFieldUnits` applied to `tameSymbolUnit v a b`, and this map
is a group homomorphism. So it suffices to prove the two laws for
`tameSymbolUnit`, as identities in the commutative group `Fˣ`. They follow from
`valuationOrder_mul` and the integer-power laws `zpow_add` and `mul_zpow`. For
example, in the first argument the exponents are \((r+r')s\) for the sign,
\(s\) for \(aa'\) and \(-(r+r')\) for \(b\).

**Exchange.** The unit for \((b,a)\) is the inverse of the unit for \((a,b)\),
because \((-1)^{-1}=-1\) and \(rs=sr\). Reduction preserves inverses.

**Principal units.** A unit `u` of `A` with `v (u - 1) < 1` reduces to one.
Mathlib's `ValuationSubring.ker_unitGroupToResidueFieldUnits` and
`ValuationSubring.mem_principalUnitGroup_iff` describe the kernel of reduction by
this inequality, stated for the valuation of `A`.
`Valuation.isEquiv_valuation_valuationSubring` transfers the inequality from `v`
to that valuation. If `v (a - 1) < 1`, then `v a = 1` by
`Valuation.map_eq_of_sub_lt`, so `a` is a unit of `A`.
`tameSymbol_unitGroup_left` then writes `tameSymbol v a b` as a power of the
reduction of `a`, which is one.

**Complementary pairs.** Let `a + b = 1`. Since exchanging the arguments inverts
the value, the proof may assume `v a ≤ v b`. It then distinguishes the cases of
Milnor's proof.

- If `v a < 1` (positive order), then \(b-1=-a\) has valuation less than one.
  So `tameSymbol v b a = 1` by the principal-unit lemma, and
  `tameSymbol v a b = 1` by exchange.
- If `1 < v b` (negative order), the proof applies the negative-order case below
  to the pair \((b,a)\) and uses exchange.
- Otherwise `v a = v b = 1`, both entries are units of `A`, and
  `tameSymbol_unitGroup_unitGroup` gives one.

In the negative-order case `1 < v a`, we have \(v(b)=v(1-a)=v(a)\) by
`Valuation.map_sub_eq_of_lt_right`. Hence \(\operatorname{ord}_v(b)=r\), where
\(r=\operatorname{ord}_v(a)\). The unit \(-b/a\) has valuation one. Also
\(-b/a-1=-(a+b)/a=-a^{-1}\) has valuation less than one, so \(-b/a\) reduces to
one. The integer \(r^2+r\) is even (`Int.even_mul_succ_self`), so
\((-1)^{r^2}=(-1)^{-r}\). Therefore
\((-1)^{r^2}a^rb^{-r}=(-b/a)^{-r}\), and its reduction is one.

**The homomorphism.** `MilnorK2.tameResidue` is `MilnorK2.lift` applied to
`tameSteinbergSymbol v`. Its value on generators is `MilnorK2.lift_symbol`. The
orientation lemma combines `MilnorK2.tameResidue_symbol` with
`tameSymbol_unitGroup_uniformizer`.

## Sources

- John Milnor, *Introduction to Algebraic K-Theory* (1971), Lemma 11.5, printed
  p. 98 (PDF p. 102). The lemma defines
  \(d_v(x,y)=(-1)^{v(x)v(y)}x^{v(y)}/y^{v(x)} \bmod \mathfrak p\) for a discrete
  valuation \(v\) onto \(\mathbb Z\), and proves that it is a Steinberg symbol.
  The proof of \(d_v(1-x,x)=1\) treats \(v(x)>0\), \(v(x)<0\), the
  corresponding cases for \(1-x\), and the case where both orders are zero.
  Milnor notes that \(d_v\) gives a homomorphism from \(K_2F\) to the residue
  field units. The formula is the one above with \(v(x)=\operatorname{ord}_v(x)\).
  The proof does not use the surjectivity of \(v\), so the module allows any
  valuation with values in `ℤᵐ⁰`.
  This module does not formalize the surjectivity of the homomorphism or the
  continuity of the symbol, which the lemma also asserts.
  Registered as `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
- Hyman Bass and John Tate, *The Milnor ring of a global field* (1973),
  Proposition 4.5(e), typescript p. 23 (proceedings p. 371, PDF p. 25). There,
  the degree-two boundary map \(\partial_v : K_2F \to K_1k(v)\) sends
  \(\ell(a)\ell(b)\) to the reduction of \((-1)^{v(a)v(b)}a^{v(b)}/b^{v(a)}\).
  `MilnorK2.tameResidue_symbol` states this formula for the homomorphism
  `MilnorK2.tameResidue`. Bass and Tate obtain \(\partial_v\) from the
  homomorphism \(\partial_\pi\) of Proposition 4.3, defined with a local
  parameter \(\pi\) satisfying \(v(\pi)=1\) (typescript pp. 20–22). This module
  does not formalize that construction or compare it with
  `MilnorK2.tameResidue`.
  Registered as `bass-tate-1973-milnor-ring-global-field`, SHA-256
  `e1ac8c15b1d5c1ef9d1512e7aec48720aa1ce97880e5b55e002d9617b361654f`.
