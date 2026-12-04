import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential

/-! # Analytic inputs to Matsushima's decomposition for the norm-one group

Four statements about a discrete subgroup `Δ` of the norm-one group `G¹` with compact
quotient `Δ \ G¹`, its smooth functions `S∞` (`harrisUnitarySmoothQuotient`), a Lie action `π`
differentiating right translation, and a square-integrable realization
`L : HarrisUnitaryQuotientL2`. Together with the facts proved in
`HarrisUnitarySmoothDifferential`, they are the analytic content of Matsushima's
decomposition `HarrisUnitaryMatsushimaSpectrumStatement` (Borel–Wallach, VII.3.2):

* `HarrisUnitarySmoothProjectionStatement`: the orthogonal projection onto a closed invariant
  subspace maps smooth functions to smooth functions;
* `HarrisUnitaryHarishChandraStatement`: the compact-finite smooth constituent of an
  irreducible closed invariant subspace is an irreducible admissible `(𝔤, K)`-module;
* `HarrisUnitarySmoothCohomologyFiniteStatement`: the relative cohomology of the smooth
  functions with coefficients in a finite-dimensional representation is finite-dimensional;
* `HarrisUnitarySmoothSeparationStatement`: a cocycle whose projection to each summand of a
  Hilbert decomposition is a coboundary is itself a coboundary, when the cohomology in its
  degree is finite-dimensional (Borel–Wallach, Lemma VII.3.3).

This file states them and does not prove them. See `HarrisUnitaryMatsushimaInputs.md`. -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisUnitaryStabilizerPair n I d

local instance (Δ : Subgroup (HarrisUnitaryGroup n I d)) :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- Smooth regularity of spectral projections: for a closed subspace `H` of a
square-integrable realization that is invariant under right translation, every smooth
function `f` decomposes as `f = h + (f - h)` with `h` smooth, the class of `h` in `H` and the
class of `f - h` orthogonal to `H`. Equivalently, the orthogonal projection onto `H` maps the
class of a smooth function to the class of a smooth function. -/
def HarrisUnitarySmoothProjectionStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (L : HarrisUnitaryQuotientL2 n I d Δ) (H : Submodule ℂ (Lp ℂ 2 L.measure)),
    IsClosed (H : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ H → L.rightAction g f ∈ H) →
    ∀ f : harrisUnitarySmoothQuotient n I d Δ, ∃ h : harrisUnitarySmoothQuotient n I d Δ,
      L.smoothEmbedding h ∈ H ∧ L.smoothEmbedding f - L.smoothEmbedding h ∈ Hᗮ

/-- Harish-Chandra's admissibility and irreducibility for the summands of the quotient: if
`H` is a nonzero closed invariant subspace of a square-integrable realization with no closed
invariant subspaces other than `0` and `H`, then the compact-finite smooth functions whose
class lies in `H` (`harrisUnitaryConstituent`), with the restricted compact and Lie actions,
form an irreducible admissible `(𝔤, K)`-module. -/
def HarrisUnitaryHarishChandraStatement : Prop :=
  ∀ (hn : 1 < n) (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (H : Submodule ℂ (Lp ℂ 2 L.measure))
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H),
    H ≠ ⊥ →
    (∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H → IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H) →
    IsIrreducibleGKModule
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
        (BGChase.restrictLie π _
          (harrisUnitaryConstituent_lie (Nat.zero_lt_of_lt hn) hπ L hHc hHi)) ∧
      IsAdmissibleGKModule
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))

/-- Finite-dimensionality of the smooth relative cohomology: with coefficients restricted
from a finite-dimensional representation `(ρ, ξ)` of the norm-one group, every relative
cohomology space `H^q(𝔤, K; S∞ ⊗ W)` is finite-dimensional. -/
def HarrisUnitarySmoothCohomologyFiniteStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
    (_ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (_ : IsHarrisUnitaryDifferential ρ ξ) (q : ℕ),
    Module.Finite ℂ ((P).tensorCohomology (harrisUnitarySmoothCompactAction n I d Δ) π
      (ρ.comp (Kc).subtype) ξ q)

/-- Separation of coboundaries (Borel–Wallach, Lemma VII.3.3): let `(H j)` be a Hilbert
decomposition of a square-integrable realization into closed invariant subspaces, and let
`p j` be the smooth projections onto them (the class of `p j f` is the orthogonal
projection of the class of `f` onto `H j`). If `H^{q+1}(𝔤, K; S∞ ⊗ W)` is
finite-dimensional, then a cocycle `c` of degree `q + 1` is a coboundary as soon as each
projected cocycle `(p j ⊗ 1) ∘ c` is the differential of a cochain of degree `q`. -/
def HarrisUnitarySmoothSeparationStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
    (_ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (J : Type) (H : J → Submodule ℂ (Lp ℂ 2 L.measure)),
    (∀ j, IsClosed (H j : Set (Lp ℂ 2 L.measure))) →
    (∀ j g f, f ∈ H j → L.rightAction g f ∈ H j) →
    IsHilbertSum ℂ (fun j => ↥(H j)) (fun j => (H j).subtypeₗᵢ) →
    ∀ (p : J → harrisUnitarySmoothQuotient n I d Δ →ₗ[ℂ] harrisUnitarySmoothQuotient n I d Δ),
    (∀ j f, L.smoothEmbedding (p j f) ∈ H j ∧
      L.smoothEmbedding f - L.smoothEmbedding (p j f) ∈ (H j)ᗮ) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
      (_ : IsHarrisUnitaryDifferential ρ ξ) (q : ℕ),
    Module.Finite ℂ ((P).tensorCohomology (harrisUnitarySmoothCompactAction n I d Δ) π
      (ρ.comp (Kc).subtype) ξ (q + 1)) →
    ∀ c ∈ (P).cocycles ((harrisUnitarySmoothCompactAction n I d Δ).tprod (ρ.comp (Kc).subtype))
        (lieTensorRepresentation π ξ) (q + 1),
    (∀ j, ∃ b ∈ (P).cochains
        ((harrisUnitarySmoothCompactAction n I d Δ).tprod (ρ.comp (Kc).subtype))
        (lieTensorRepresentation π ξ) q,
      chevalleyEilenbergDifferential (lieTensorRepresentation π ξ) q b =
        ⇑(((p j).rTensor W).compAlternatingMap c)) →
    ∃ b ∈ (P).cochains
        ((harrisUnitarySmoothCompactAction n I d Δ).tprod (ρ.comp (Kc).subtype))
        (lieTensorRepresentation π ξ) q,
      chevalleyEilenbergDifferential (lieTensorRepresentation π ξ) q b = ⇑c

end Langlands.Shimura
