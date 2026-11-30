# Three properties of the local monodromy at `∞` of a complex on the affine line

The module `Langlands.Correspondence.Laumon.FourierRanks` defines, for a bounded constructible
complex `K` on the affine line `A = fourierLine k` over a finite field `k`, the local monodromy
`infinityMonodromy k ℓ K n = (𝓗ⁿK)_{η_∞}` at the end `∞` of `A`, a finite-dimensional
representation of `Gal(k((1/x))^sep/k((1/x)))` over `E = PadicAlgCl ℓ`. Laumon's proofs of
Proposition (2.3.1.1) and Corollaire (2.3.1.2) (Laumon 1987, pp. 158–159) use three properties
of these representations without comment. This module states them as `Prop`-valued
definitions. It does not prove them.

| Statement | Content | Source in Laumon 1987 |
| --- | --- | --- |
| `PerverseInfinityDegreeStatement` | for perverse `K`, only degree `-1` contributes at `∞` | (2.2.1) and the proof of Lemme (2.2.1.1), p. 155 |
| `InfinitySlopeBaseChangeStatement` | slope dimensions at `∞` do not change under a finite extension of `k` | (2.1.1), p. 151; (2.1.2), (2.1.2.4)–(2.1.2.5), p. 152 |
| `InfinityKernelLineStatement` | the kernels `Lψ(ax)` at `∞` are lines, additive in `a`, of Swan conductor `1` for `a ≠ 0` | (0.2), p. 134; Exemple (1.1.3), pp. 138–140; Exemple (2.1.2.8) and (2.1.3), p. 154; proof of (2.3.1.1), p. 159 |

## Notation

The notation is that of `FourierRanks.md`. `k` is a finite field of characteristic `p`, `ℓ ≠ p`
a prime and `E = PadicAlgCl ℓ` the algebraic closure of `ℚ_ℓ`. Complexes are objects of
`Dᵇc(A)⟦Λ⟧` with `Λ = Profinite.padicAlgClRingObj ℓ`. `curveCohomologySheaf ℓ A K n` (module
`EulerPoincare`) is the cohomology sheaf `𝓗ⁿK`. `infinityMonodromy k ℓ K n` is the monodromy of
the pullback `infinityEndSheaf k ℓ K n` of `𝓗ⁿK` to the punctured henselian trait at `∞`,
restricted to the Galois group of the completion `k((1/x))`. It is defined as the zero
representation when that pullback is not lisse, and `InfinityEndLisseStatement` of
`FourierRanks` states that the pullback is always lisse. `slopeSummand (MonoidHom.id _) V μ` and
`ladicSwan (MonoidHom.id _) V` (module `Slopes`) are the slope-`μ` summand `V_μ` and the Swan
conductor `s(V)` of Laumon (2.1.2.4)–(2.1.2.5), p. 152. `fourierBaseChange k ℓ k₁ K` is the
pullback `K_{k₁}` of `K` to `A_{k₁}`. `fourierFibreKernel k ℓ ψ a` (module `FourierRealization`)
is the restriction of the Fourier kernel `Lψ(xx')` to the fibre `A × {a}`, the sheaf `Lψ(ax)`
on `A` placed in degree `0`. `ladicCharacterLine χ` (module `SlopeCalculus`) is the line `E` on
which a group acts through a character `χ` with values in `Eˣ`. `FiniteRepresentation.Equiv`
is an isomorphism of representations: a linear equivalence that commutes with the actions.

## Statements

### `PerverseInfinityDegreeStatement`

For every bounded constructible `K` on `A` whose Weil realization is perverse
(`WeilComplex.IsCurvePerverse`) and every `n ≠ -1`,
`Module.finrank E (infinityMonodromy k ℓ K n) = 0`.

Laumon, (2.2.1), p. 155: for a perverse sheaf `K` on a curve the local monodromy is concentrated
in degree `-1`. The proof of Lemme (2.2.1.1), p. 155, gives the reason: `𝓗⁰K` has punctual
support, `𝓗⁻¹K` has no sections with punctual support, and the other `𝓗ⁿK` vanish
([BBD] (4.0)). These are the two conditions of `WeilComplex.IsCurvePerverse`. The punctured
trait at `∞` maps to the generic point of `A`. A sheaf with finite support has zero stalk there,
so the pullback of `𝓗⁰K` to the punctured trait at `∞` is zero, and so is the pullback of every
`𝓗ⁿK` with `n ∉ {-1, 0}`. The zero sheaf is lisse with zero monodromy. If a pullback were not
lisse, `infinityMonodromy` would be the zero representation by definition. So the statement says
the same thing whichever branch of the definition is taken.

The statement lets the signed sums over degrees in `infinitySlopeRank`, `infinitySlopeSwan` and
`slopeOneTwistedSwan` of `FourierRanks` be computed from degree `-1` alone, where they are the
negatives of Laumon's invariants of `F_{η_∞}`, `F = 𝓗⁻¹K`.

### `InfinitySlopeBaseChangeStatement`

For a finite field `k₁` that is a `k`-algebra, a complex `K` on `A`, `n ∈ ℤ` and `μ ∈ ℝ`, the
slope-`μ` summand of `infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n`, computed with the
upper ramification groups of `Gal(k₁((1/x))^sep/k₁((1/x)))`, has the same dimension as the
slope-`μ` summand of `infinityMonodromy k ℓ K n`, computed with those of
`Gal(k((1/x))^sep/k((1/x)))`.

Since `k₁` is a finite field and `k → k₁` is a ring map of fields, `k₁` is a finite extension of
`k`. The extension `k₁((1/x)) / k((1/x))` is then finite and unramified: `1/x` is a uniformizer of
both fields and the residue extension `k₁ / k` is separable (Laumon (2.1.1), p. 151, for the
Galois and inertia groups of a henselian trait). Choose a separable closure `Ω` of
`k₁((1/x))`. It is also a separable closure of `k((1/x))`, and with this choice the absolute
Galois group `G₁ = Gal(Ω/k₁((1/x)))` is the open subgroup of `G = Gal(Ω/k((1/x)))` that fixes
`k₁((1/x))`. The quotient of `G` by its normal subgroup `G₁` is the Galois group of the finite
extension, `Gal(k₁/k)`. Because the extension is unramified, `G₁` contains the inertia group
`I` of `G`, and `I` is also the inertia group of `G₁`. The Herbrand function of an unramified
extension is the identity, so the upper ramification groups agree at every nonnegative index:
`G₁^λ = G^λ` for all real `λ ≥ 0`. Hence also the groups `G^{λ+}` (the closure of the union of
the `G^v` with `v > λ`) agree for `λ ≥ 0`, in particular the wild inertia `P = G^{0+}`. These
are the groups that define the slope summands: Laumon, (2.1.2), p. 152, defines the slopes of a
representation of `G` as those of its restriction to `P`, and the module `Slopes` forms `V_0 =
V^P` and, for `λ > 0`, `V_λ` from `G^{λ+}` and `G^λ`. The pullback `𝓗ⁿ(K_{k₁})` is the pullback
of `𝓗ⁿK`, so its local monodromy at `∞` is the restriction of that of `𝓗ⁿK` to `G₁`. The slope
decompositions of the two representations are therefore the same decomposition of the same
space, and the dimensions agree. The statement compares only dimensions. It does not identify
the two Galois groups or the two carriers in Lean.

The two statements `FourierLocalRankStatement` and `FourierLissityAtFinitePointsStatement` of
the module `FourierRanks` give formulas at a closed point of the dual line with residue field
`k₁`. In these formulas the invariants of `K` at `∞` (`infinitySlopeRank`, `infinitySlopeSwan`)
are computed over `k`, while the twisted Swan conductor (`slopeOneTwistedSwan`) is computed over
`k₁` for the pullback `K_{k₁}`. This statement lets the two be compared.

### `InfinityKernelLineStatement`

For a nontrivial additive character `ψ : k → E` there is a family `χ : k → (Gal(k((1/x))^sep/
k((1/x))) →* Eˣ)` of characters such that

* `χ (a + b) = χ a * χ b` for all `a, b ∈ k`;
* for every `a ∈ k`, `infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0` is isomorphic to
  `ladicCharacterLine (χ a)`;
* for `a ≠ 0`, `ladicSwan (MonoidHom.id _) (ladicCharacterLine (χ a)) = 1`.

Two characters must be kept apart. Laumon fixes in (0.2), p. 134, a nontrivial additive character
`θ` of the prime field `𝔽_p` and writes every additive character of `k = 𝔽_q` as
`y ↦ θ(Tr_{k/𝔽_p}(b y))` for a unique `b ∈ k`. The character `ψ` of the statement is a
character of `k` itself, so `ψ(y) = θ(Tr_{k/𝔽_p}(b y))` for a unique `b`, and `b ≠ 0` because
`ψ` is nontrivial.

The kernel. The Library's Fourier kernel (`arithmeticFourierKernel`, built on weil-conjectures'
`condensedFourierKernel`) is the Artin–Schreier sheaf of degree `q = |k|`: the covering
`u ↦ u^q − u` of the additive group, a torsor under `(k, +)`, pushed out by the character `ψ` of
`k`. This is Laumon's Lang isogeny of `J = 𝔾_a` over `𝔽_q` (Exemple (1.1.3), pp. 138–140),
which he writes `x ↦ x − x^q`; the change of sign `u = −x` replaces the character by its
inverse. Its fibre over `x' = a` is `Lψ(ax)`, the sheaf of the torsor `u^q − u = ax`. At `∞` take the uniformizer `t = 1/x`. The
torsor becomes `u^q − u = a/t`, and `Gal(k((1/x))^sep/k((1/x)))` acts on the line
`Lψ(ax)_{η_∞}` through the character `σ ↦ ψ^{±1}(σ(u) − u)` of the deck group `(k, +)` (the sign
depends on the normalization of the pushout, which the statement does not fix).

Reduction to Laumon's example. Let `f = [k : 𝔽_p]` and `w = Σ_{i=0}^{f−1} (bu)^{p^i}`. Since
`b^q = b`, `w^p − w = (bu)^q − bu = b(u^q − u) = ba/t`. A deck translation `u ↦ u + c` with
`c ∈ k` sends `w` to `w + Tr_{k/𝔽_p}(bc)`. So `ψ(c) = θ(Tr_{k/𝔽_p}(bc))` is the value of `θ` on
the translation of `w` induced by `c`, and the character `σ ↦ ψ^{±1}(σ(u) − u)` is the character
`σ ↦ θ^{±1}(σ(w) − w)` of the degree-`p` Artin–Schreier covering `w^p − w = ba/t`. For `a ≠ 0`,
`π = t/(ba)` is a uniformizer of `k((1/x))` and `w^p − w = 1/π`. Laumon, Exemple (2.1.2.8), p. 154:
the covering `(1/π')^p − 1/π' = 1/π`, with deck group `𝔽_p`, defines through `θ⁻¹` the
character `L_θ(1/π)` of Swan conductor `1` (Laumon cites [Se 1] chap. IV, §2, exercice 5). With
`1/π' = w`, the line `Lψ(ax)_{η_∞}` is `L_θ(1/π)` or its dual, and by (2.1.3), p. 154, duality
preserves slopes and the Swan conductor (`(L_θ(1/π))^∨ ≅ L_{θ⁻¹}(1/π)`). So the Swan conductor
is `1` for `a ≠ 0`. In the proof of (2.3.1.1), p. 159, Laumon uses that
`Lψ(x(a₁' − a₂'))_{η_∞}` has slope `1` for `a₁' ≠ a₂'`.

Additivity. The trivialization (1.1.3.2), p. 139, `m^* L ≅ pr₁^* L ⊗ pr₂^* L` of the
Artin–Schreier sheaf `L` on `𝔾_a`, pulled back along `(ax, bx)` (notation (1.1.3.6)), gives
`Lψ(ax) ⊗ Lψ(bx) ≅ Lψ((a + b)x)`, hence the additivity of the family. For `a = 0` the kernel is
the constant sheaf, and additivity forces `χ 0 = 1`. Additivity also gives
`χ a · (χ b)⁻¹ = χ (a − b)`, which has Swan conductor `1` for `a ≠ b`.

The statement asserts the existence of the family and does not name the characters. The normal
form of the character `Lψ(c/t)` is the subject of `ArtinSchreierPoleOneStatement` (module
`ArtinSchreierBreak`), which states that `σ ↦ ψ(−a_σ)` for a root `u` of `u^q − u = c/t` and
`a_σ = σ(u) − u` is a continuous character with a finite model, of Swan conductor `1` for
`c ≠ 0`. Matching `Lψ(ax)_{η_∞}` with the parameter `c = a` or `c = −a` of that statement depends
on the normalizations of `Lψ` and of the Frobenius. The existence form does not depend on them.

The statement asks neither continuity nor a finite model for the characters. The local monodromy
of a lisse sheaf is a continuous representation defined over a finite extension of `ℚ_ℓ`
(Laumon (2.1.2) and Remarque (2.1.2.1), p. 152), and both properties transport along
isomorphisms (`IsLadicContinuous.of_equiv` and `IsLadicDefinedOverFiniteExtension.of_equiv`,
module `Langlands.Correspondence.HenniartLadicTransport`).

## Dependencies

The module imports `Langlands.Correspondence.Laumon.FourierRanks`. Its statements use, from the
Library, `infinityMonodromy`, `fourierBaseChange` (module `FourierRanks`), `fourierLine`,
`fourierFibreKernel`, `weilRealization` (module `FourierRealization`), `slopeSummand` and
`ladicSwan` (module `Slopes`), `ladicCharacterLine` (module `SlopeCalculus`) and
`FiniteRepresentation.Equiv` (module `Langlands.Weil.Representation.Basic`); from weil-conjectures,
`WeilComplex.IsCurvePerverse`; and from Mathlib, `PadicAlgCl`, `LaurentSeries`,
`SeparableClosure` and `AddChar`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (0.2), p. 134; Exemple (1.1.3), pp. 138–140, with
  (1.1.3.2), p. 139, and (1.1.3.6), p. 140; (2.1.1), p. 151; (2.1.2) with Remarque (2.1.2.1) and
  (2.1.2.4)–(2.1.2.5), p. 152; Exemple (2.1.2.8) and (2.1.3), p. 154; (2.2.1) and the proof of
  Lemme (2.2.1.1), p. 155; the proof of Proposition (2.3.1.1), pp. 158–159.
