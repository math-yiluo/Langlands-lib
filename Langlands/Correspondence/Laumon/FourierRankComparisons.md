# Local invariants on the affine line: the comparisons behind the Fourier rank formulas

Laumon 1987, proof of Proposition (2.3.1.1), pp. 158–159, computes the stalk ranks of the Fourier
transform `K' = FTψ(K)` of a complex `K` on the affine line `A` over a finite field `k`. The
tool is the Grothendieck–Ogg–Shafarevich formula (2.2.1.2), p. 156, on `A ⊂ ℙ¹` for the complexes
`K ⊗ Lψ(ax)`. The computation uses several identifications of local invariants that Laumon leaves
implicit. This module states them for the invariants of the modules `EulerPoincare` and
`FourierRanks`. It does not prove them.

## Notation and conventions

The notation is that of `FourierRanks.md`. `k` is a finite field of characteristic `p`, `ℓ ≠ p`
a prime, and `E = PadicAlgCl ℓ`. The affine line is `A = fourierLine k` with coordinate `x`.
Complexes are objects of `Dᵇc(A)⟦Λ⟧` with `Λ = Profinite.padicAlgClRingObj ℓ`. The invariants
are those of the module `EulerPoincare`, all **signed**:

* the generic rank `r(K) = genericRank`;
* the stalk rank `r_x(K) = stalkRank`;
* the total conductor `a_x(K) = totalConductor` at a closed point `x`;
* the compact-support Euler characteristic `χ_c(A_k̄, K) = compactEulerCharacteristic`.

`deg(x) = [κ(x) : k]` is weil-conjectures' `Scheme.Hom.degreeOver`. The local monodromy of
`𝓗ⁿK` at the end `∞` of `A` is `infinityMonodromy k ℓ K n`, a representation of the absolute
Galois group of `k((1/x))`. `infinitySwan k ℓ K = Σ_n (-1)ⁿ s((𝓗ⁿK)_{η_∞})` is the signed Swan
conductor at `∞`. `infinityTwistedMonodromy k ℓ K n ψ a` is the tensor product of
`(𝓗ⁿK)_{η_∞}` with the local monodromy at `∞` of the kernel line
`Lψ(ax) = fourierFibreKernel k ℓ ψ a` (all from the module `FourierRanks`).

## `AffineLineEulerPoincareStatement`

For every bounded constructible complex `K` on `A`,

`χ_c(A_k̄, K) = r(K) − Σ_x deg(x) a_x(K) − s_∞(K)`,

the sum over the closed points of `A`, with `s_∞(K) = infinitySwan k ℓ K`.

*Origin.* This is (2.2.1.2) for the extension by zero `j_!K` of `K` along `j : A → ℙ¹`, in the
form used in the proof of (2.3.1.1), p. 158. Here `χ(ℙ¹_k̄, E) = 2`, and the local terms of
`j_!K` at the closed points of `A` are those of `K`. At `∞` the stalk of `j_!K` vanishes, so
`a_∞(j_!K) = r(K) + s_∞(K)`. Hence

`χ_c(A_k̄, K) = χ(ℙ¹_k̄, j_!K) = 2 r(K) − Σ_x deg(x) a_x(K) − (r(K) + s_∞(K))`.

The Swan term at `∞` is computed from the local monodromy `(𝓗ⁿK)_{η_∞}`. As a representation of
the absolute Galois group of the completion `k((1/x))`, this is `infinityMonodromy k ℓ K n`.
Laumon's Swan conductor of that representation is the conductor `ladicSwan` of the module
`Slopes`, Laumon (2.1.2.5).

## `InfinityMonodromyRankStatement`

For every `n`, `dim (𝓗ⁿK)_{η_∞} = dim (𝓗ⁿK)_η̄`, the dimension of the generic geometric stalk
`genericStalk ℓ A (curveCohomologySheaf ℓ A K n)`.

*Origin.* Laumon (2.1.1), p. 151, and Remarque (2.1.2.1), p. 152, which identifies sheaves on the
punctured trait with representations through the fibre at a geometric point. The punctured
henselian trait at `∞` maps to the
generic point of `A`. A geometric point of the trait therefore lies over the generic point, and
the stalk of `𝓗ⁿK` there is a generic geometric stalk. Its dimension does not depend on the
choice of the geometric point.

## `FourierKernelTwistStatement`

Let `a ∈ k` and `L = Lψ(ax) = fourierFibreKernel k ℓ ψ a`. For every complex `K` on `A`:

* `r(K ⊗ L) = r(K)`;
* `a_x(K ⊗ L) = a_x(K)` at every closed point `x` of `A`;
* for every `n`, the local monodromy at `∞` of `𝓗ⁿ(K ⊗ L)` is isomorphic to
  `infinityTwistedMonodromy k ℓ K n ψ a` (an isomorphism of representations,
  `FiniteRepresentation.Equiv`).

*Origin.* Proof of (2.3.1.1), pp. 158–159. Laumon applies (2.2.1.2) to `K ⊗ Lψ(xs')` and writes
the result with the local terms `a_x(K)` of `K` itself. The kernel `L` is a lisse sheaf of rank
one on `A`, so `𝓗ⁿ(K ⊗ L) = 𝓗ⁿK ⊗ L`. This multiplies no generic or
stalk dimension. At a closed point `x` the line `L` is unramified, so tensoring with it does
not change Swan conductors at `x`. At `∞` the local monodromy of a tensor product is the tensor
product of the local monodromies.

## `ConstantExtensionEulerCharacteristicStatement`

For a finite extension `k ⊂ k₁` and a complex `K` on `A`, with
`K_{k₁} = fourierBaseChange k ℓ k₁ K` on `A_{k₁} = fourierLine k₁`:

`χ_c(A_{k₁}, K_{k₁}) = χ_c(A_k̄, K)`.

*Origin.* Proof of (2.3.1.1), p. 158, where the stalk of `K'` at a closed point of degree `> 1` is
computed over its residue field. Both sides are Euler characteristics of the compactly supported
cohomology of the same complex on the geometric fibre of `A`. One is computed over an algebraic
closure of `k₁`, the other over one of `k`, and the two closures are isomorphic over `k`.

## `ReflectionTwistRankStatement`

For a complex `K` on `A` let

`T(K) = (-1)^*K ⊗ E(−1)`,

where `-1 = fourierNegation k` is the reflection `x ↦ −x` and `E(−1)` is the Tate twist
`boundedConstructibleTateTwist ℓ A (−1) 0`. This is the functor in
`ArithmeticFourierInversionStatement` (module `FourierRealization`), the inversion
`FTψ(FTψ(K)) ≅ (-1)^*K(−1)` of Laumon (1.2.2.1), p. 141, and (1.3.2.3). Then:

* `r(T(K)) = r(K)`;
* `r_x(T(K)) = r_y(K)` for closed points `x`, `y` of `A` with `y = −x`.

*Origin.* Laumon deduces the inverse formulas (i)'–(iii)' of (2.3.1.1) from (i)–(iii) "par
involutivité de la transformation de Fourier-Deligne (1.3.2.3)", p. 159. The Tate twist is lisse of rank one, and the reflection is an automorphism
of `A` over `k`. So the geometric stalks of `𝓗ⁿT(K)` at `x` and at the generic point are those of
`𝓗ⁿK` at `−x` and at the generic point, up to a twist of the Frobenius action.

## `FourierBaseChangePointsStatement`

Let `k ⊂ k₁` be a finite extension of finite fields and `a₁ ∈ k₁`. Write `z(a₁)` for the point
`fourierBaseChangePoint k k₁ a₁` of `A` under the rational point `a₁` of `A_{k₁}`. Then:

* `z(a₁)` is a closed point of `A`: its residue field embeds into `k₁`, so it is finite;
* the reflection maps `z(a₁)` to `z(−a₁)` and fixes the origin `fourierPoint k 0`;
* for a closed point `x` of `A`, at most `deg(x)` elements `a₁ ∈ k₁` satisfy `z(a₁) = x`.

*Origin.* These are the facts about points used in the proof of (2.3.1.1), pp. 158–159. There
the stalk of `K'` at a closed point `s'` is computed by proper base change at a rational point
over a finite extension. The proof of (i) uses a parameter `a'` outside a finite set ("pour
presque tout `a'`", p. 159), chosen at a point where `K'` is lisse. The
reflection commutes with the base change `A_{k₁} → A` and maps the rational point `a₁` of
`A_{k₁}` to `−a₁`. If `z(a₁) = x`, the rational point `Spec k₁ → A` factors through
`Spec κ(x)`. This gives a `k`-embedding `κ(x) → k₁` that sends the class of the coordinate to
`a₁`, so distinct `a₁` give distinct embeddings. There are at most `[κ(x) : k]` such embeddings.

## How the statements enter (2.3.1.1)

The statements combine with `FourierStalkEulerCharacteristicStatement`,
`CurvePerverseLissityStatement` and the other statements of the module `FourierRanks`. Let
`a₁ ∈ k₁` and `L = Lψ∘Tr(a₁x)` on `A_{k₁}`.

* The stalk rank of `K'` at the point under `a₁` is `−χ_c(A_{k₁}, K_{k₁} ⊗ L)`.
* `AffineLineEulerPoincareStatement` over `k₁` and `FourierKernelTwistStatement` turn this into
  `−r(K_{k₁}) + Σ deg(x) a_x(K_{k₁}) + s_∞(K_{k₁} ⊗ L)`.
* `ConstantExtensionEulerCharacteristicStatement`, with `AffineLineEulerPoincareStatement` over
  `k` and over `k₁`, compares `r − Σ deg(x) a_x` over `k₁` with the same quantity over `k`. This
  also needs the Swan conductors at `∞` over `k` and over `k₁` to agree.
* `InfinityMonodromyRankStatement` writes `r(K)` as the signed dimension of the local monodromy
  at `∞`. The slope decomposition then splits it as
  `r(K) = r_{[0,1[}(K) + r_{1}(K) + r_{]1,∞[}(K)`.
* `ReflectionTwistRankStatement` and `FourierBaseChangePointsStatement` transport (i)–(iii)
  for `K'` to the inverse formulas (i)'–(iii)' for `K`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (1.2.2.1), p. 141; (1.3.2.3); (2.1.1), p. 151;
(2.1.2.1), p. 152;
(2.2.1.2), p. 156; Proposition (2.3.1.1) and its proof, pp. 158–159.
