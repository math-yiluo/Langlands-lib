import Langlands.Algebra.EnvelopingModuleSymbolAction
import Mathlib.RepresentationTheory.Subrepresentation

/-! # Equivariance of the filtration and the symmetric algebra action -/

set_option autoImplicit false

namespace Langlands.Algebra.FilteredModule

variable {k K V : Type*} [CommRing k] [Monoid K] [AddCommGroup V] [Module k V]

variable (F : ℕ → Submodule k V) (σ : Representation k K V)
  (hF : ∀ g n v, v ∈ F n → σ g v ∈ F n)

/-- The representation induced on the quotient in degree `n`. -/
def pieceRepresentation (n : ℕ) : Representation k K (Piece F n) :=
  let σn := σ.subrepresentation (F n) fun g _ hv ↦ hF g n _ hv
  σn.quotient ((previous F n).comap (F n).subtype) fun g v hv ↦ by
    change σ g v.val ∈ previous F n
    cases n with
    | zero =>
      have hzero : (v : V) = 0 := by simpa [previous] using hv
      simp [previous, hzero]
    | succ n => exact hF g n _ hv

/-- A filtration-preserving representation acts on the associated graded module. -/
noncomputable def gradedRepresentation : Representation k K (Graded F) :=
  Representation.directSum (pieceRepresentation F σ hF)

@[simp]
theorem gradedRepresentation_of (g : K) (n : ℕ) (v : F n) :
    gradedRepresentation F σ hF g (of F n v) = of F n ⟨σ g v, hF g n v v.property⟩ := by
  rw [gradedRepresentation, Representation.directSum_apply]
  simp only [of, LinearMap.comp_apply, DirectSum.lmap_lof]
  rfl

end Langlands.Algebra.FilteredModule

namespace Langlands.Algebra.UniversalEnveloping

variable {k K L V : Type*} [Field k] [Monoid K] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "A" => UniversalEnvelopingAlgebra k L
local notation "lieι" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "S" => SymmetricAlgebra k L
local notation "j" => SymmetricAlgebra.ι k L

/-- An algebra map sending Lie generators to Lie generators preserves the
enveloping algebra filtration. -/
theorem map_mem_degreeFiltration_of_ι (φ : A →ₐ[k] A) (τ : L →ₗ[k] L)
    (hφ : ∀ x, φ (lieι x) = lieι (τ x)) {n : ℕ} {a : A} (ha : a ∈ degreeFiltration k L n) :
    φ a ∈ degreeFiltration k L n := by
  have h1 : (degreeOne k L).map φ.toLinearMap ≤ degreeOne k L := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hc
    obtain ⟨x, hx⟩ := hb
    change lieι x = b at hx
    subst b
    change φ (algebraMap k A r + lieι x) ∈ degreeOne k L
    rw [map_add, φ.commutes, hφ]
    exact (degreeOne k L).add_mem
      (degreeFiltration_one k L ▸ algebraMap_mem_degreeFiltration k L r 1)
      (generator_mem_degreeOne k L (τ x))
  have hn : (degreeFiltration k L n).map φ.toLinearMap ≤ degreeFiltration k L n := by
    simpa only [degreeFiltration, Submodule.map_pow] using pow_le_pow_left' h1 n
  exact hn (Submodule.mem_map_of_mem ha)

variable (ρ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V)
  (σ : Representation k K V) (W : Subrepresentation σ)
  (φ : K → UniversalEnvelopingAlgebra k L →ₐ[k] UniversalEnvelopingAlgebra k L)
  (τ : K → L →ₗ[k] L)
  (hφ : ∀ (g : K) (x : L), φ g (UniversalEnvelopingAlgebra.ι k x) =
    UniversalEnvelopingAlgebra.ι k (τ g x))
  (hcov : ∀ g a v, σ g (ρ a v) = ρ (φ g a) (σ g v))

local notation "F" => moduleFiltration L ρ W.toSubmodule
local notation "P" => FilteredModule.Graded F

include hφ hcov in
theorem moduleFiltration_invariant (g : K) (n : ℕ) (v : V) (hv : v ∈ F n) :
    σ g v ∈ F n :=
  map_mem_moduleFiltration (L := L) ρ W.toSubmodule (φ g) (σ g)
    (fun _ _ h ↦ map_mem_degreeFiltration_of_ι (φ g) (τ g) (hφ g) h)
    (fun _ hw ↦ W.apply_mem_toSubmodule g hw) (hcov g) hv

/-- The group action induced on the associated graded of an equivariant enveloping module. -/
noncomputable def moduleGradedRepresentation : Representation k K P :=
  FilteredModule.gradedRepresentation F σ (moduleFiltration_invariant ρ σ W φ τ hφ hcov)

local notation "γ" => moduleGradedRepresentation (L := L) ρ σ W φ τ hφ hcov
local notation "α" => moduleSymmetricAction (L := L) ρ W.toSubmodule

include hφ hcov in
/-- The action on the associated graded intertwines the symmetric algebra
action with the map induced by the action on the Lie generators. -/
theorem moduleGradedRepresentation_symmetric (g : K) (a : S) (v : P) :
    γ g (α a v) = α (SymmetricAlgebra.lift ((j).comp (τ g)) a) (γ g v) := by
  let β := SymmetricAlgebra.lift ((j).comp (τ g))
  change γ g (α a v) = α (β a) (γ g v)
  induction a using SymmetricAlgebra.induction generalizing v with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply]
    rfl
  | ι x =>
    have h : γ g * moduleLieSymbol (L := L) ρ W.toSubmodule x =
        moduleLieSymbol (L := L) ρ W.toSubmodule (τ g x) * γ g := by
      apply FilteredModule.linearMap_ext F (N := P)
      intro n w
      simp only [moduleGradedRepresentation, Module.End.mul_apply, moduleLieSymbol_of,
        FilteredModule.gradedRepresentation_of]
      congr 1
      exact Subtype.ext ((hcov g (lieι x) w).trans (congrArg (fun z ↦ ρ z (σ g w)) (hφ g x)))
    simpa only [β, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, moduleSymmetricAction_ι,
      Module.End.mul_apply] using DFunLike.congr_fun h v
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

end Langlands.Algebra.UniversalEnveloping
