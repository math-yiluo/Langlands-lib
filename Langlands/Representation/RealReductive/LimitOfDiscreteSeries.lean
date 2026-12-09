import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.TensoringFunctor

/-!
# Limits of discrete series

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with a compact Cartan subalgebra
`𝔥` (in the applications `R` is the identity component `R_H.identityComponent` of a real reductive
group `R_H : RealReductiveGroup 𝔸 H`), this module defines

* `R.IsLimitOfDiscreteSeries 𝔥 λ Δ⁺ δ`: the Harish-Chandra module of `δ` is Zuckerman's
  tensoring functor `p_λ(HC(π) ⊗ HC(F))` applied to a discrete series `π` of regular parameter
  `λ + μ` and an irreducible finite-dimensional `F` of lowest weight `−μ` (Knapp 1986, §XII.7,
  printed p. 460);
* `R.IsNondegenerateParameter 𝔥 λ Δ⁺`: `⟨λ, α⟩ ≠ 0` for every `Δ⁺`-simple compact root `α`
  (Knapp 1986, Theorem 12.26 (b));
* `HilbertRepresentation.subrepresentation`: the restriction of a Hilbert representation to a
  subgroup, on a closed invariant subspace;
* `R_H.IsNondegenerateLimit δ`: `δ` is irreducible, and its space is the internal direct sum of
  finitely many closed `H⁰`-invariant subspaces, each a limit of discrete series of `H⁰` with
  nondegenerate data;
* `R_H.IsFineLimit δ`: moreover, for one such constituent, no root `α` with `⟨λ, α⟩ = 0` has its
  reflection realized in `H` (Knapp–Zuckerman 1982, Part II, §12, printed p. 473).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

open MeasureTheory

universe u v w

/-! ## Subrepresentations on closed invariant subspaces -/

namespace HilbertRepresentation

variable {H : Type v} [Group H] [TopologicalSpace H]

/-- **The restriction of `δ` to a subgroup `S` on a closed `S`-invariant subspace `V`**: the
Hilbert representation of `S` on `V` by the restricted operators `δ(g)|_V`. -/
def subrepresentation (δ : HilbertRepresentation.{v, w} H) (S : Subgroup H)
    (V : Submodule ℂ δ.Space) (hV : IsClosed (V : Set δ.Space))
    (hinv : ∀ g ∈ S, ∀ v ∈ V, δ.action g v ∈ V) : HilbertRepresentation.{v, w} S where
  Space := V
  completeSpace := by
    have : IsClosed (V : Set δ.Space) := hV
    exact IsClosed.completeSpace_coe
  action :=
    { toFun := fun g => (δ.action (g : H)).restrict (fun v hv => hinv g g.2 v hv)
      map_one' := by
        ext v
        simp
      map_mul' := fun g h => by
        ext v
        simp }
  continuous_action := by
    have h := δ.continuous_action
    refine Continuous.subtype_mk ?_ _
    exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

end HilbertRepresentation

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]

namespace RealReductiveGroup

/-! ## Limits of discrete series of a group with a compact Cartan subalgebra -/

section Limits

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **Nondegenerate data** (Knapp 1986, §XII.7, Theorem 12.26 (b), printed p. 460):
`⟨λ, α⟩ ≠ 0` for every simple compact root `α` of `Δ⁺`. -/
def IsNondegenerateParameter (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ)) : Prop :=
  ∀ α, IsSimpleRoot Δ α → R.IsCompactRoot 𝔥 α → R.rootPairing 𝔥 lam α ≠ 0

/-- **Limits of discrete series** (Knapp 1986, §XII.7, printed p. 460, with the tensoring functor
of §X.9, printed p. 378). `𝔥` is a compact Cartan subalgebra, `λ` a Harish-Chandra parameter,
`Δ` a positive system making `λ` dominant, and there are

* an analytically integral form `μ`, dominant for `Δ`, with `λ + μ` regular;
* a Haar measure `m` on `⁰G` and a discrete series `π` of parameter `λ + μ`
  (`IsDiscreteSeriesOfParameter`);
* an irreducible finite-dimensional Hilbert representation `F`;
* the `χ` with `IsInfinitesimalCharacterOfParameter 𝔥 Δ λ 0 χ` (the forms restricted to
  `𝔥 ∩ 𝔨 = 𝔥`);
* Harish-Chandra modules `(ρ_δ, dδ)`, `(ρ_π, dπ)` and `(ρ_F, dF)` of `δ`, `π` and `F`
  (`IsHarishChandraModuleOf`, on `harishChandraSpace` of `toFrechet`), such that `HC(F)` has a
  nonzero vector on which `X ∈ 𝔥` acts by `−μ(X)` and the root spaces of `−α`, `α ∈ Δ`, act by
  `0` (lowest weight `−μ`), and `IsTensoringImage (ρ_δ, dδ) (ρ_π, dπ) (ρ_F, dF) χ`.

The predicate is defined for every `R` but is intended for connected groups:
`IsNondegenerateLimitSubspace` applies it to the identity component `R.identityComponent`. -/
def IsLimitOfDiscreteSeries (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G) : Prop :=
  R.IsCompactCartan 𝔥 ∧ R.IsHarishChandraParameter 𝔥 lam ∧ R.IsPositiveSystem 𝔥 Δ ∧
    R.IsDominant 𝔥 Δ lam ∧
    ∃ mu : 𝔥 →ₗ[ℝ] ℂ, R.IsAnalyticallyIntegral 𝔥 mu ∧ R.IsDominant 𝔥 Δ mu ∧
      R.IsRegularParameter 𝔥 (lam + mu) ∧
      ∃ (_ : MeasurableSpace R.zeroGroup) (_ : BorelSpace R.zeroGroup) (m : Measure R.zeroGroup)
        (π : HilbertRepresentation.{v, w} G), R.IsDiscreteSeriesOfParameter 𝔥 (lam + mu) m π ∧
      ∃ F : HilbertRepresentation.{v, w} G, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
      ∃ χ : R.envelopingCenter → ℂ,
        R.IsInfinitesimalCharacterOfParameter 𝔥
          ((fun α => α ∘ₗ R.compactPartInclusion 𝔥) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔥) 0 χ ∧
      ∃ (ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet))
        (dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet))
        (ρπ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
        (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
        (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
        IsHarishChandraModuleOf R δ.toFrechet ρδ dδ ∧ IsHarishChandraModuleOf R π.toFrechet ρπ dπ ∧
        IsHarishChandraModuleOf R F.toFrechet ρF dF ∧
        (∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
          (∀ X : 𝔥, dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-mu X) • f) ∧
          ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔥 (-α), dF Y f = 0) ∧
        IsTensoringImage ρδ dδ ρπ dπ ρF dF χ

end Limits

/-! ## Nondegenerate and fine limits of a possibly disconnected group -/

section Disconnected

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 H)

/-- **A closed `H⁰`-invariant subspace carrying a nondegenerate limit of discrete series of
`H⁰`**: on `V`, the restriction of `δ` to `H⁰` is a limit of discrete series for
`R.identityComponent` with nondegenerate data. -/
def IsNondegenerateLimitSubspace (δ : HilbertRepresentation.{v, w} H)
    (V : Submodule ℂ δ.Space) : Prop :=
  ∃ (hV : IsClosed (V : Set δ.Space))
    (hinv : ∀ g ∈ Subgroup.connectedComponentOfOne H, ∀ v ∈ V, δ.action g v ∈ V)
    (𝔥 : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ)
    (Δ : Set (𝔥 →ₗ[ℝ] ℂ)),
    R.identityComponent.IsLimitOfDiscreteSeries 𝔥 lam Δ
        (δ.subrepresentation (Subgroup.connectedComponentOfOne H) V hV hinv) ∧
      R.identityComponent.IsNondegenerateParameter 𝔥 lam Δ

/-- **Nondegenerate limits of discrete series** of a possibly disconnected group (Knapp 1986,
§XII.7, Theorem 12.26, printed p. 460; Borel–Wallach 2000, II.5.5): `δ` is irreducible and its
space is the internal direct sum of finitely many closed `H⁰`-invariant subspaces, each carrying
a limit of discrete series of `H⁰` with nondegenerate data. -/
def IsNondegenerateLimit (δ : HilbertRepresentation.{v, w} H) : Prop :=
  δ.IsIrreducible ∧
    ∃ (n : ℕ) (V : Fin n → Submodule ℂ δ.Space), DirectSum.IsInternal V ∧
      ∀ i, R.IsNondegenerateLimitSubspace δ (V i)

/-- **Fine limits** (Knapp–Zuckerman 1982, Part II, §12, printed p. 473): `δ` is a nondegenerate
limit, and for one nonzero closed `H⁰`-invariant subspace carrying a limit of discrete series of
`H⁰` with data `(𝔥, λ, Δ)`, no root `α` of `𝔥` with `⟨λ, α⟩ = 0` has its reflection realized by
an element of `H` (`IsRealizedReflection R`). -/
def IsFineLimit (δ : HilbertRepresentation.{v, w} H) : Prop :=
  R.IsNondegenerateLimit δ ∧
    ∃ (V : Submodule ℂ δ.Space) (hV : IsClosed (V : Set δ.Space))
      (hinv : ∀ g ∈ Subgroup.connectedComponentOfOne H, ∀ v ∈ V, δ.action g v ∈ V)
      (𝔥 : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : 𝔥 →ₗ[ℝ] ℂ)
      (Δ : Set (𝔥 →ₗ[ℝ] ℂ)),
      V ≠ ⊥ ∧
      R.identityComponent.IsLimitOfDiscreteSeries 𝔥 lam Δ
        (δ.subrepresentation (Subgroup.connectedComponentOfOne H) V hV hinv) ∧
      R.identityComponent.IsNondegenerateParameter 𝔥 lam Δ ∧
      ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.identityComponent.IsRoot 𝔥 α →
        R.identityComponent.rootPairing 𝔥 lam α = 0 →
          ¬ R.identityComponent.IsRealizedReflection R 𝔥 α

end Disconnected

end RealReductiveGroup

end Langlands.RealReductive
