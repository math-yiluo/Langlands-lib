# Laws of the archimedean Hilbert symbols

The module `Langlands.KTheory.ArchimedeanHilbertSymbolStatement` defines the
proposition `Langlands.KTheory.ArchimedeanHilbertSymbolLawsStatement`. It
states that the real and complex Hilbert pairings satisfy the Steinberg law,
are jointly continuous and are nondegenerate on units modulo `n`-th powers.
The file states these laws and does not prove them.

## The statement

The proposition is the conjunction of a real clause and a complex clause.

1. **Real field.** For every `n : ℕ` and `hn : n = 1 ∨ n = 2`, let
   `s := realHilbertSymbol n hn : ℝˣ →* ℝˣ →* rootsOfUnity n ℝ` and
   `q := pairingOnUnitPowerQuotient n s`. Then
   - `s a b = 1` for all `a b : ℝˣ` with `(a : ℝ) + (b : ℝ) = 1`;
   - `fun p : ℝˣ × ℝˣ ↦ s p.1 p.2` is continuous;
   - `q` is injective, and so is `q.flip`.
2. **Complex field.** For every `n : ℕ` with `[NeZero n]`, the same three
   assertions hold for `s := complexHilbertSymbol n :
   ℂˣ →* ℂˣ →* rootsOfUnity n ℂ`, `q := pairingOnUnitPowerQuotient n s` and
   units `a b : ℂˣ` with `(a : ℂ) + (b : ℂ) = 1`.

The orders are exactly those at which the module
`Langlands.KTheory.ArchimedeanHilbertSymbol` defines the pairings: `n = 1` and
`n = 2` over `ℝ`, the orders of the real roots of unity
(`exists_isPrimitiveRoot_real_iff`), and every positive `n` over `ℂ`.
`realHilbertSymbol 2` takes the value `-1` on pairs of negative units and `1`
on all other pairs. `realHilbertSymbol 1` and `complexHilbertSymbol n` are
constant with value `1`.

## The induced pairing and nondegeneracy

`pairingOnUnitPowerQuotient n s` (module `Langlands.KTheory.HilbertPowerQuotient`)
is the pairing
`UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F` induced by `s` on
`UnitsModPow F n`, the quotient `Fˣ/Fˣⁿ` of the unit group by its subgroup of
`n`-th powers. On the classes of two units it takes the value of `s` on those
units. Injectivity of `q` means that distinct classes `x ≠ y` give distinct
homomorphisms `q x ≠ q y`. Since `q` is a homomorphism, this says that a class
`x` with `q x y = 1` for every class `y` is the identity class. `q.flip` is
Mathlib's `MonoidHom.flip`, the pairing with its arguments exchanged, so its
injectivity is the same condition in the second argument. Together the two
conditions say that both adjoint homomorphisms
`Fˣ/Fˣⁿ → Hom(Fˣ/Fˣⁿ, μₙ(F))` are injective.

## Topologies

`ℝˣ` and `ℂˣ` carry Mathlib's instance `Units.instTopologicalSpaceUnits`, the
topology induced by `a ↦ (a, a⁻¹)` into `F × Fᵐᵒᵖ`. Since inversion is
continuous away from `0` in `ℝ` and in `ℂ`, this is the subspace topology of
the nonzero elements. The domain `ℝˣ × ℝˣ` (or `ℂˣ × ℂˣ`) has the product
topology, so continuity is joint continuity in both arguments. The codomain
`rootsOfUnity n F` is a subgroup of `Fˣ` and carries the subtype topology.

## Relation to the sources

Moore lists on p. 169 properties of the norm residue symbol `( , )` of a
locally compact field `k`, with values in the group `E_k` of roots of unity of
`k`. Two of them are the laws stated here.

- (4)′: `(s, t) = (s, (1 − s)t)` for `s ≠ 1`. With `t = 1` and bilinearity
  (1)′ this gives `(s, 1 − s) = 1`. This is the Steinberg law, the first
  assertion in each clause.
- (5)′: `( , )` is continuous from `k* × k*` into `E_k`.

On p. 170 Moore defines the integer-valued cocycle `b₀` on `ℝ* × ℝ*`, with
value `1` when both arguments are negative and `0` otherwise, and observes
that its reduction modulo `2` is the real norm residue symbol. Under the
identification `0 ↦ 1`, `1 ↦ −1` this reduction is `realHilbertSymbol 2`. For
`k = ℂ` the only such cocycle in Moore's classification is trivial (p. 170 and
Theorem 3.2), which matches the constant pairing `complexHilbertSymbol n`.

Moore does not state the nondegeneracy on these pages. It is the
archimedean case of the nondegeneracy of the norm residue pairing on
`k*/k*ⁿ`, and it follows from the square classes that Moore uses in the
proof of Theorem 3.2 on p. 172. There he notes that a real cocycle trivial on
squares depends only on the signs of its arguments, because the squares in
`ℝ*` are the positive reals, and that every nonzero complex number is a
square. In detail:

- for `n = 2` over `ℝ`, the classes in `ℝˣ/ℝˣ²` are those of `1` and `-1`,
  and `realHilbertSymbol 2 (-1) (-1) = -1 ≠ 1`, so the class of `-1` pairs
  nontrivially with itself in either argument;
- for `n = 1` over `ℝ`, every unit is a first power, so `ℝˣ/ℝˣ¹` is trivial;
- over `ℂ`, every nonzero complex number has an `n`-th root for every
  positive `n`, so `ℂˣ/ℂˣⁿ` is trivial.

In the last two cases injectivity holds because the domain has one element.
This reasoning explains why the statement is expected to hold. The file does
not prove it.

## Source

C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
Publications Mathématiques de l'IHÉS 35 (1968), 5–70, §3. The properties
(1)′–(5)′ of the norm residue symbol are on p. 169. The cocycle `b₀` and the
complex case are on p. 170, the statement of Theorem 3.2 is on p. 171, and the
square-class argument ending its proof is on p. 172. These are the page
numbers printed at the foot of the pages, which are PDF pp. 13–16. Literature
ID `moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
