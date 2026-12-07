# Irreducible admissible blocks of `GL_1(F)` are characters

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneBlockCharacter`.

Here `F` is a field with `RCLike F`, that is `ℝ` or `ℂ`, and `Block F 1` is the structure of the
module `Archimedean.Basic`: a space of smooth complex functions of moderate growth on
`GL_1(F) = F^×` that is stable under right translation `R(h) f = f(· h)` by every `h` and under
right derivatives `R(X)`. Its `(𝔤, K)`-module is the space `b.KFinite` of `K`-finite functions,
`K = U(1, F)` (that is `{±1}` or the unit circle), with `K` acting by `b.gkRep` and
`ℂ ⊗_ℝ 𝔤𝔩_1(F)` acting by `b.gkLie`.

## Main result

`exists_character`: if the `(𝔤, K)`-module of `b` is irreducible and admissible
(`Block.IsIrreducibleAdmissible`), there is a function `χ ∈ b.KFinite` with `χ(1) = 1` and
`χ(g h) = χ(g) χ(h)` for all `g, h`, such that every `f ∈ b.KFinite` is a multiple `c χ`.
So the block is one character of `F^×`; `χ` is smooth because it lies in the block's space.

This is the familiar fact that an irreducible admissible `(𝔤, K)`-module of an abelian group is
one-dimensional, proved here in the realization of the Library's blocks.

## Proof as implemented

The group `GL_1(F)` is commutative (`gl_one_mul_comm`). So right translations commute with each
other (`rightTranslation_comm`) and with right derivatives (`rightDerivative_rightTranslation`,
from `iteratedRightDerivative_rightTranslation` of `Archimedean.Basic`, since `h⁻¹ X h = X`).
They also preserve `b.KFinite` (`rightTranslation_mem_kFinite`): the `K`-orbit span of
`R(h) f` is the image under `R(h)` of the `K`-orbit span of `f`.

1. `exists_common_eigenvector`. A commuting family of endomorphisms of a complex vector space
   that preserves a nonzero finite-dimensional subspace `W` has a common eigenvector in `W`.
   Take a nonzero invariant subspace `U ≤ W` of least dimension. Each operator has an
   eigenvalue `c` on `U`. The `c`-eigenspace in `U` is again invariant, because the operators
   commute, and it is nonzero, so by minimality it is all of `U`. Hence every vector of `U` is
   a common eigenvector.
2. `exists_kEigenvector`. `b.KFinite` is nonzero (irreducibility includes `Nontrivial`). The
   `K`-orbit span of a nonzero `f₀ ∈ b.KFinite` is finite-dimensional and `K`-stable, and `K`
   is commutative. Step 1 gives a nonzero `f₁ ∈ b.KFinite` that is an eigenvector of every
   `R(k)`, `k ∈ K`.
3. `exists_kCharacter`. Choose `g₀` with `f₁(g₀) ≠ 0`. Then
   `λ(k) = f₁(g₀ k) / f₁(g₀)` is the eigenvalue of `R(k)` on `f₁`. It is a continuous character
   of `K`, continuous because `f₁` is continuous and `K → GL_1(F)` is continuous
   (`continuous_unitary_toUnits`).
4. `finiteDimensional_isotypic`. The `K`-finite functions on which `K` acts by `λ` form a
   finite-dimensional space. The proof embeds this space into the `K`-intertwiners from the
   `1 × 1` matrix representation `τ(k) = λ(k)` into `b.gkRep`, by `v ↦ (x ↦ x₀ v)`
   (`finiteDimensional_eigen_of_intertwiners`, stated for any representation). Admissibility
   (`IsAdmissibleGKModule`) says that this space of intertwiners is finite-dimensional.
5. `exists_translation_eigenfunction`. The `λ`-isotypic space contains `f₁` and is preserved by
   every right translation `R(h)`, since `R(h)` commutes with `K`. Step 1 for the family of all
   `R(h)` gives a nonzero `f₂` with `R(h) f₂ = c_h f₂`. Evaluating at `1` gives
   `f₂(h) = c_h f₂(1)`, so `f₂(1) ≠ 0`. Then `χ = f₂ / f₂(1)` satisfies `χ(1) = 1` and
   `R(h) χ = χ(h) χ`, that is, `χ(g h) = χ(g) χ(h)`.
6. `eq_smul_of_irreducible`. The line `ℂ χ` is a `(𝔤, K)`-submodule of `b.KFinite`.
   `K` acts on it by `χ`. For a right derivative,
   `(R(X) χ)(g) = (R(X) R(g) χ)(1) = χ(g) (R(X) χ)(1)`, so `R(X) χ = (R(X) χ)(1) χ`. The
   complexified Lie algebra acts through `z ⊗ X ↦ z R(X)` (`kFiniteLie_tmul`). The line is
   nonzero, so by irreducibility it is all of `b.KFinite`.
