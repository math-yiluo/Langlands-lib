# First-order deformations of the Harris CM moduli problem

This file defines the first-order test bases and the tangent fibres of the Library's Harris CM
moduli presheaf. It states, and does not prove, that these tangent fibres have dimension
`n - 1`, in a form natural in the coefficients. The module
`HarrisTaylorCMLevelDimensionReduction` proves that this statement implies
`CMLevelRelativeDimensionStatement` (`HarrisTaylorCMLevelDimensionStatement.lean`).

All declarations are in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. They
take the same variables and named prerequisite hypotheses as `CMLevelRelativeDimensionStatement`:
the central simple unitary datum `D` over the CM field `F` with totally real subfield `E`, the
Harris signature charts `C`, and the named prerequisites `preservation`, …, `htor`. Below, "…"
stands for that argument list. `moduli` stands for the presheaf tower
`smallLevelClassPresheafTower …` (`HarrisTaylorCMRepresentabilityStatement.lean`): its value at
a small level `U` is the presheaf of normalized classes (rational isogeny classes of polarized
abelian schemes with `A`-action, with level orbits, componentwise over the connected
components of the base) on the componentwise admissible CM bases.

For a field `κ` and `k : ℕ`, `κ ⊕ κᵏ` is the trivial square-zero extension
`TrivSqZeroExt κ (Fin k → κ)`, the ring `κ × κᵏ` with `(a, v)(b, w) = (ab, aw + bv)`. Its
spectrum is a one-point thickening of `Spec κ`, and `Spec (κ ⊕ κ¹)` is the dual numbers
over `κ`. The ring maps `fstMap κ k : κ ⊕ κᵏ → κ`, `constMap κ k : κ → κ ⊕ κᵏ` and
`tangentMap κ φ = TrivSqZeroExt.map φ : κ ⊕ κᵏ → κ ⊕ κˡ` for a `κ`-linear `φ : κᵏ → κˡ` come
from `Langlands.AlgebraicGeometry.FirstOrderLifts` (`FirstOrderLiftsRelativeDimension.lean`).

## Definitions

- `firstOrderTest κ β k`. For a field `κ : Type` with a structure morphism
  `β : Spec κ ⟶ Spec F`, the admissible test base `specTest (κ ⊕ κᵏ) (Spec (constMap κ k) ≫ β)`
  (`specTest` is in `HarrisTaylorCMDivisionCriteria.lean`): `Spec (κ ⊕ κᵏ)` over `Spec F`
  through `Spec κ`. The ring `κ ⊕ κᵏ` is noetherian (instance
  `isNoetherianRing_trivSqZeroExt`), as `specTest` requires.
- `firstOrderTestPoint κ β k : specTest κ β ⟶ firstOrderTest κ β k`, the closed point
  `Spec (fstMap κ k)`.
- `firstOrderTestMap κ β φ : firstOrderTest κ β l ⟶ firstOrderTest κ β k`, the morphism
  `Spec (tangentMap κ φ)` for a `κ`-linear map `φ : κᵏ → κˡ`.
  `firstOrderTestPoint_comp_firstOrderTestMap` proves that it is compatible with the closed
  points.
- `tangentFibre … U κ β x k`. For a class `x` of `(moduli).obj U` over `specTest κ β`, the
  classes `y` over `firstOrderTest κ β k` whose restriction along `firstOrderTestPoint` is `x`.
- `tangentFibreMap … U κ β x φ : tangentFibre … x k → tangentFibre … x l`, restriction of
  classes along `firstOrderTestMap κ β φ`.

## The statements

- `CMLevelTangentDimensionStatement … U`. For every field `κ : Type`, every structure morphism
  `β : Spec κ ⟶ Spec F` and every class `x` of `(moduli).obj U` over `Spec κ`, there is a
  `κ`-vector space `W` with `Module.Finite κ W` and `Module.finrank κ W = n - 1`, together with
  bijections

  `e k : tangentFibre … U κ β x k ≃ (W →ₗ[κ] (Fin k → κ))`

  for all `k : ℕ`, such that `e l (tangentFibreMap … φ y) = φ ∘ₗ e k y` for every `κ`-linear
  `φ : κᵏ → κˡ` and every `y`.
- `CMTangentDimensionStatement …`. If `A` is a division algebra
  (`∀ a : A, a ≠ 0 → IsUnit a`), and `3 ≤ n` or `E` has a real place `τ` other than the
  distinguished place `C.distinguished`, then `CMLevelTangentDimensionStatement … U` holds for
  every `U : SmallCMLevel D`. These are exactly the hypotheses of
  `CMLevelRelativeDimensionStatement`.

Informally: the first-order deformations of every point of the moduli problem with
coefficients in `κᵏ` are `Hom_κ(W, κᵏ)` for an `(n - 1)`-dimensional `W`. For `k = 1` this is
the tangent space `Hom_κ(W, κ)` of the moduli problem at `x`. The bijections are required to be
natural in all linear maps `κᵏ → κˡ`, not only to exist. A bijection of sets
`tangentFibre … x 1 ≃ Hom_κ(W, κ)` alone says nothing about dimension when `κ` is infinite.
Naturality forces the bijections to be linear isomorphisms. The module
`FirstOrderLiftsRelativeDimension` uses exactly this naturality (`eq_finrank_of_natural`).

The statement quantifies over all fields `κ` with any structure morphism to `Spec F`, not only
over residue fields of closed points. The reduction applies it at the residue field of an
arbitrary point of a representing scheme.

## Sources

- K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, PhD thesis, Harvard
  University (2008), revision of 14 March 2021, registered as
  `lan-2008-pel-thesis-revision-2021`, SHA-256
  `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079` (printed page = PDF
  page − 28 in this range). Corollary 2.2.4.10 (printed p. 159, one-based PDF p. 187): for a
  small surjection `R̃ ↠ R` with kernel `I`, the liftings of `(A, λ, i)` form a torsor under
  the `k`-linear maps `W → I`, where `W` is the quotient (2.2.4.11) of
  `Lie∨_{A₀∨} ⊗_k Lie∨_{A₀}` by the relations of symmetry under `λ₀` and compatibility with the
  `O`-action. Corollary 2.2.4.12 (printed pp. 159–160, PDF pp. 187–188): the dimension of the
  space of first-order deformations is `r = dim_ℂ Sym_ϱ(V₀)`. Theorem 2.2.4.13 (printed p. 160,
  PDF p. 188): with level structure the deformation functor is prorepresented by
  `Λ[[x₁, …, x_r]]`.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Math. Studies 151 (2001), §III.1, printed pp. 91–92 (one-based PDF pp. 99–100):
  for sufficiently small `U` the moduli functor `X_U` is represented by a smooth projective
  scheme over `F`. Registered as `harris-taylor-2001-geometry-cohomology-simple-shimura`,
  SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
- R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, printed p. 391 (PDF p. 19): smoothness for sufficiently small level, proved with
  the deformation theory of Grothendieck–Messing. Registered as
  `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.

This is how the statement arises from the sources. For the small surjection `κ ⊕ κᵏ ↠ κ` the
kernel is `I = κᵏ`, and the constant deformation (the pullback of `x` along
`Spec (κ ⊕ κᵏ) → Spec κ`) is a base point of the torsor of Corollary 2.2.4.10. The torsor is
then identified with `Hom_κ(W, κᵏ)`, compatibly with maps of the kernels `κᵏ → κˡ`. In
characteristic zero, level structures extend uniquely along nilpotent thickenings: the
torsion of an abelian scheme is then finite étale, and the étale site does not change under
a nilpotent thickening. A standard computation of `Sym_ϱ(V₀)` for algebras of unitary type
gives `dim W = Σ_τ p_τ q_τ` over the real places `τ` of `E`. For the signatures of the charts
`C`, `(n - 1, 1)` at the distinguished place and `(n, 0)` at the others, this is `n - 1`, the
count recalled in `HarrisTaylorCMLevelDimensionStatement.md`.

## Scope relative to the sources

The statement is broader than the cited results in three ways, which a proof must address.

- **The data.** As for `CMLevelRelativeDimensionStatement`, the datum `D` and the charts `C`
  need not satisfy the finite-place assumptions of Harris–Taylor §I.7 (printed pp. 51–55).
  The deformation computation involves only the Lie algebra and its signatures, which the
  charts fix; see `HarrisTaylorCMLevelDimensionStatement.md` for these assumptions.
- **The fields.** In Lan's §2.2 the residue field `k` is of finite type over the base (the
  standing assumptions recalled in the proof of Proposition 2.2.4.9, printed p. 158, PDF
  p. 186). Here `κ` is any field over `F`, for example the function field of a
  positive-dimensional subvariety. Corollary 2.2.4.10 is derived from Proposition 2.1.3.2
  (printed p. 119, PDF p. 147), the deformation theory of morphisms between smooth schemes
  along a square-zero closed immersion, which is stated without such a finiteness assumption.
- **The moduli presheaf.** The tangent fibre consists of normalized classes of the Library's
  presheaf, not of Lan's deformation functor with a fixed identification of the closed fibre.
  The presheaf takes rational isogeny classes with level orbits. A proof must compare these
  classes over `Spec (κ ⊕ κᵏ)` with deformations of a representative of `x`. The expected
  tool is the rigidity of the objects at a sufficiently small level.

The statement does not assert that the moduli problem is representable. It concerns the
presheaf at every small level `U`, whether or not a representing scheme exists.
