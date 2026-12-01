# Henniart's twisting character on a CM field

`Langlands.Global.Harris.henniartTwistingCharacter` proves the Library proposition
`Langlands.Global.Harris.HenniartTwistingCharacterStatement` (module
`Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction`). Every CM
number field `F : Type` has a Hecke character `φ` with `IsHenniartTwistingCharacter φ`:
`φ` is conjugate inverse (`IsConjugateInverse φ`, that is `φ(c x) = φ(x)⁻¹` on idele
classes for the arithmetic complex conjugation `c`), and at every infinite place `v` its
component `φ.infiniteComponent v` is `z ↦ (z / |z|)^ε` with `ε = 1` or `ε = −1`, where `z`
is the image of the local unit under `extensionEmbedding v`. The character constructed
here has `ε = 1` at every infinite place.

## Source

G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
Bordeaux 13 (2001), 167–187, registered as `henniart-2001-langlands-locale-gln-jtnb`
(SHA-256 `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`): §5.11 states
the requirement on `φ` (a character of `A_Fˣ / Fˣ` with `φ ∘ c = φ⁻¹` and
`φ_τ(z) = (τz / |τz|)^{±1}` for every complex embedding `τ` of `F`) and §5.12 proves its
existence, both on printed p. 182 (PDF p. 17). Henniart chooses a character `φ∞` of `F∞ˣ`
of the required shape. It extends the archimedean component `η∞` of the quadratic
character `η` of `F/F^c`, and since `η` is trivial on the relevant elements, `φ∞` is
trivial on the kernel `H` of `F∞ˣ → A_Fˣ / Fˣ N_{F/F^c}(A_Fˣ)`. He then extends the
character of the compact subgroup `F∞ˣ / H` to the locally compact abelian group
`A_Fˣ / Fˣ N_{F/F^c}(A_Fˣ)`.

## Proof in the Library

The Lean proof follows a different route: it specializes the weight-one conjugate-inverse
character of `Langlands.Global.cmHalfWeightCharacter` (the proof of
`Langlands.Global.CMHalfWeightCharacterStatement`, after Harris–Taylor 2001, proof of
Corollary VII.2.8).

1. `HenniartTwisting.chosenEmbeddingType` is the infinity type with exponent `1` at
   `σ` when `σ` is the chosen embedding `(InfinitePlace.mk σ).embedding` of its place, and
   `0` otherwise. So it is `1` at `v.embedding` for every infinite place `v`
   (`chosenEmbeddingType_embedding`, from `InfinitePlace.mk_embedding`). On a totally
   complex field `v.embedding` is not real, so its conjugate differs from it while
   defining the same place, and the type is `0` at the conjugate
   (`chosenEmbeddingType_conjugate_embedding`).
2. `chosenEmbeddingType_isPureOfWeight_one`: on a totally complex field the type is pure of
   weight one. Every embedding `σ` is `v.embedding` or its conjugate for `v = mk σ`
   (`InfinitePlace.embedding_mk_eq`), and in both cases the two exponents of the pair are
   `1` and `0`.
3. `cmHalfWeightCharacter`, applied to this type and the empty set of finite places,
   gives a Hecke character `φ` with `φ(c x) = φ(x)⁻¹` for every idele class `x`, which is
   `IsConjugateInverse φ` verbatim, and with
   `φ.atInfinity x * ∏_τ |x_τ| = InfinityType.toCharacter chosenEmbeddingType x` on the
   archimedean ideles.
4. For an infinite place `v` and a local unit `x`, the archimedean idele
   `HarrisDatum.single v x` (equal to `x` at `v` and `1` elsewhere) gives
   `φ.infiniteComponent v x = φ.atInfinity (single v x)`
   (`HarrisDatum.infiniteComponent_eq_atInfinity`), the product of absolute values is
   `|z|` (`HarrisDatum.norm_coordinate_single`) and the algebraic character is
   `z^1 · z̄^0 = z` (`HarrisDatum.toCharacter_single` and step 1), with
   `z = extensionEmbedding v x`. Hence `φ.infiniteComponent v x · |z| = z`; since
   `z ≠ 0`, `φ.infiniteComponent v x = z / |z| = (z / |z|)^1`, and `ε = 1` works.

The module uses only results of the Library and Mathlib, and no hypothesis beyond those of
the statement.
