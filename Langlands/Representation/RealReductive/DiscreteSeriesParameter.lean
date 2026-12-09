import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Representation.RealReductive.Tempered

/-!
# The infinitesimal character of a Harish-Chandra parameter

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with complexified Lie algebra
`𝔤_ℂ = R.complexLieAlgebra`, an elliptic Cartan subalgebra `𝔥` (`R.IsEllipticCartan 𝔥`) with
compact part `𝔟 = 𝔥 ∩ 𝔨`, a positive system `Δ⁺` of the roots of `𝔟`, forms `λ : 𝔟 → ℂ` and
`ν : 𝔞_G → ℂ` (`𝔞_G = R.lieSplitComponent`), and a function `χ` on the centre
`Z(𝔤_ℂ) = R.envelopingCenter` of the universal enveloping algebra, this module defines
the following (`Δ⁺` and `W(B : G⁰)` are finite, which the module does not prove; it uses
`finsum` and `finprod`)

* `R.IsInfinitesimalCharacterOfParameter 𝔥 Δ⁺ λ ν χ`: some `𝔤_ℂ`-module has a nonzero vector `w`
  killed by the root spaces of `Δ⁺`, on which `X ∈ 𝔟` acts by `(λ − ρ_{Δ⁺})(X)`, `X ∈ 𝔞_G` by
  `ν(X)` and `z ∈ Z(𝔤_ℂ)` by `χ(z)`.
* `R.compactPartInclusion 𝔥`, the inclusion `𝔟 → 𝔥`, along which forms on `𝔥` restrict to `𝔟`.

* `R.positiveRootsOfForm 𝔥 λ`, the roots `α` with `⟨λ, α⟩ > 0`;
* `R.IsDiscreteSeriesCharacterFormula 𝔥 λ Θ`, for a function `Θ` on `⁰G` and the torus
  `B = R.compactCartanSubgroup 𝔥`:
  `Θ(b) ∏_{α∈Δ⁺} (1 − ξ_{−α}(b)) = (−1)^q Σ_{w∈W(B : G⁰)} det(w) ξ_{wλ−ρ}(b)` on the regular
  elements `b` of `B`, with `Δ⁺` the positive system of `λ`;
* `R.IsDiscreteSeriesOfParameter 𝔥 λ μ δ`, for a compact Cartan subalgebra `𝔥`, a regular
  Harish-Chandra parameter `λ`, a Haar measure `μ` on `⁰G` and an irreducible discrete series
  `δ`: a regular character function `Θ` of `δ` satisfies the character formula of `λ`.

By Knapp 1986, Lemma 8.17, (8.24)–(8.25) and Theorem 8.18 (printed pp. 219–220), exactly one `χ`
qualifies in the first definition, the value at `(λ, ν)` of the Harish-Chandra homomorphism, and
it does not depend on `Δ⁺`; the Verma module of highest weight `(λ − ρ_{Δ⁺}, ν)` (printed p. 221)
provides the module. `IsDiscreteSeriesCharacterFormula` is Harish-Chandra's character formula on
`B` (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed
p. 436), written with the shifted lattice (`λ − ρ` analytically integral), so that it needs no
character `ξ_ρ`; Theorem 16 itself assumes `G` acceptable and `λ` in its lattice `L′`. The
predicates are meant for connected groups (`R.identityComponent`, a connected `⁰G`).
This module proves none of these facts.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- **The infinitesimal character of the parameter `(λ, ν)`** (Knapp 1986, §VIII.5, Lemma 8.17,
(8.24)–(8.25), Theorem 8.18, printed pp. 219–221). `𝔥` is an elliptic Cartan subalgebra with
compact part `𝔟 = 𝔥 ⊓ R.realKAlgebra`, `Δ` is a positive system of the roots of `𝔟`, and some
complex Lie module `ρ : 𝔤_ℂ → End W` (`W` in the universe of `𝔸`, which holds the Verma modules)
has a vector `w ≠ 0` with

* `ρ(Y) w = 0` for `Y` in the root space of each `α ∈ Δ`;
* `ρ(1 ⊗ X) w = (λ(X) − ρ_Δ(X)) w` for `X ∈ 𝔟`;
* `ρ(1 ⊗ X) w = ν(X) w` for `X ∈ 𝔞_G = R.lieSplitComponent`;
* `z · w = χ(z) w` for `z ∈ Z(𝔤_ℂ) = R.envelopingCenter`, `U(𝔤_ℂ)` acting through
  `UniversalEnvelopingAlgebra.lift`. -/
def IsInfinitesimalCharacterOfParameter (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (Δ : Set ((𝔥 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] ℂ))
    (lam : (𝔥 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] ℂ)
    (ν : R.lieSplitComponent →ₗ[ℝ] ℂ) (χ : R.envelopingCenter → ℂ) : Prop :=
  R.IsEllipticCartan 𝔥 ∧ R.IsPositiveSystem (𝔥 ⊓ R.realKAlgebra) Δ ∧
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (w : W), w ≠ 0 ∧
      (∀ α ∈ Δ, ∀ Y ∈ R.rootSpace (𝔥 ⊓ R.realKAlgebra) α, ρ Y w = 0) ∧
      (∀ X : (𝔥 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra),
        ρ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) w = (lam X - rho Δ X) • w) ∧
      (∀ X : R.lieSplitComponent, ρ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) w = ν X • w) ∧
      ∀ z : R.envelopingCenter,
        UniversalEnvelopingAlgebra.lift ℂ ρ (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) w =
          χ z • w

/-- The inclusion `𝔥 ∩ 𝔨 → 𝔥`, along which forms on `𝔥` restrict to forms on `𝔥 ∩ 𝔨` (an
equality when `𝔥 ⊆ 𝔨`, as for a compact Cartan subalgebra). For a compact `𝔥`, a positive system
`Δ` and a form `λ` on `𝔥`, the infinitesimal character of `λ` is
`IsInfinitesimalCharacterOfParameter 𝔥 ((· ∘ₗ compactPartInclusion 𝔥) '' Δ)
(λ ∘ₗ compactPartInclusion 𝔥) 0 χ`. -/
def compactPartInclusion (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    (𝔥 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] 𝔥 :=
  (LieSubalgebra.inclusion (inf_le_left : 𝔥 ⊓ R.realKAlgebra ≤ 𝔥)).toLinearMap

/-! ## Discrete series of a parameter -/

section DiscreteSeries

variable (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **The positive system of a regular form** `λ`: the roots `α` of `𝔥` with `⟨λ, α⟩ > 0`. -/
def positiveRootsOfForm (lam : 𝔥 →ₗ[ℝ] ℂ) : Set (𝔥 →ₗ[ℝ] ℂ) :=
  {α | R.IsRoot 𝔥 α ∧ 0 < R.rootPairing 𝔥 lam α}

/-- **Harish-Chandra's discrete series character formula of parameter `λ`** on the compact
Cartan subgroup `B = R.compactCartanSubgroup 𝔥` (Harish-Chandra 1966, §41, Theorem 16, printed
p. 96; Knapp 1986, Theorem 12.7, printed p. 436), for a function `Θ` on `⁰G`: there are
functions `ξ` and `d` on `W = R.compactWeylGroup 𝔥` and `ζ` on forms such that

* each `ξ w` is a continuous character of `B` with differential `n · λ − ρ` and
  `d w = det(Ad(n)|_𝔥)` for every representative `n ∈ N_{G⁰}(B)` of `w` such that `Ad(n)` and
  `Ad(n)⁻¹` map `𝔥` into itself, where `Δ⁺ = positiveRootsOfForm 𝔥 λ` and `ρ = ρ_{Δ⁺}`;
* for `α ∈ Δ⁺`, `ζ α` is the character by which `B` acts on the root space of `−α`
  (`complexAdjoint`);
* for every `g ∈ ⁰G` lying in `B` with `R.IsRegular g`,
  `Θ(g) ∏_{α∈Δ⁺} (1 − ζ_α(g)) = (−1)^q Σ_{w∈W} d(w) ξ_w(g)`, with
  `q = (dim 𝔭 − dim 𝔞_G)/2 = ½ dim(⁰G/K)` (`finprod` and `finsum`; `Δ⁺` and `W` are finite). -/
def IsDiscreteSeriesCharacterFormula (lam : 𝔥 →ₗ[ℝ] ℂ) (Θ : R.zeroGroup → ℂ) : Prop :=
  ∃ (ξ : R.compactWeylGroup 𝔥 → (R.compactCartanSubgroup 𝔥 →* ℂˣ))
    (d : R.compactWeylGroup 𝔥 → ℂ) (ζ : (𝔥 →ₗ[ℝ] ℂ) → (R.compactCartanSubgroup 𝔥 →* ℂˣ)),
    (∀ w, Continuous (ξ w)) ∧
    (∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔥))
        (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule)
        (hn' : ∀ X ∈ 𝔥, R.adjoint (n : G)⁻¹ X ∈ 𝔥),
        R.IsCharacterDifferential 𝔥 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔥 n hn' lam - rho (R.positiveRootsOfForm 𝔥 lam)) ∧
        d (QuotientGroup.mk n) =
          ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ)) ∧
    (∀ α ∈ R.positiveRootsOfForm 𝔥 lam, ∀ (b : R.compactCartanSubgroup 𝔥),
      ∀ Y ∈ R.rootSpace 𝔥 (-α), R.complexAdjoint (b : G) Y = ((ζ α b : ℂˣ) : ℂ) • Y) ∧
    ∀ (g : R.zeroGroup) (hg : (g : G) ∈ R.compactCartanSubgroup 𝔥), R.IsRegular (g : G) →
      Θ g * ∏ᶠ α ∈ R.positiveRootsOfForm 𝔥 lam, (1 - ((ζ α ⟨g, hg⟩ : ℂˣ) : ℂ)) =
        (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
          ∑ᶠ w : R.compactWeylGroup 𝔥, d w * ((ξ w ⟨g, hg⟩ : ℂˣ) : ℂ)

/-- **The discrete series of parameter `λ`** (Harish-Chandra 1966, §41, Theorem 16, printed
p. 96; Knapp 1986, Theorem 12.7, printed p. 436). `𝔥` is a compact Cartan subalgebra with torus
`B = R.compactCartanSubgroup 𝔥`, `λ` is a regular Harish-Chandra parameter, `μ` is a Haar measure
on `⁰G`, `δ` is irreducible and a discrete series for `μ` (`IsDiscreteSeries`), and for some
character `η` of `A_G` some regular character function `Θ` of `δ` (`IsRegularCharacterFunction`)
satisfies the character formula `IsDiscreteSeriesCharacterFormula 𝔥 λ Θ`. -/
def IsDiscreteSeriesOfParameter (lam : 𝔥 →ₗ[ℝ] ℂ) [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) (δ : HilbertRepresentation.{v, w} G) :
    Prop :=
  R.IsCompactCartan 𝔥 ∧ R.IsHarishChandraParameter 𝔥 lam ∧ R.IsRegularParameter 𝔥 lam ∧
    μ.IsHaarMeasure ∧ δ.IsIrreducible ∧ IsDiscreteSeries R δ μ ∧
    ∃ (η : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ), IsRegularCharacterFunction δ η μ Θ ∧
      R.IsDiscreteSeriesCharacterFormula 𝔥 lam Θ

end DiscreteSeries

end RealReductiveGroup

end Langlands.RealReductive
