import Langlands.Representation.Archimedean.LowestKTypePerm

/-!
# Multiplicity one of the lowest `U(n)`-type along `U(n)`-equivariant maps

Let `a`, `b` be two lists of characters that are rearrangements of one common sorted list
`d = a ∘ σ_a = b ∘ σ_b`, whose weights are the minor weights of `(c, e)`. Every
`U(n)`-equivariant linear map from the `U(n)`-finite functions of the standard module of `a` to
those of `b` maps the lowest `U(n)`-type vector `κ ↦ M(P_{σ_a} κ)` to a multiple of
`κ ↦ M(P_{σ_b} κ)`. The proof conjugates the map by the rearrangement maps
`ComplexPermutation.permKMap` to an endomorphism of the standard module of `d` and applies the
Library's multiplicity one theorem `ComplexLowestKType.exists_smul_of_minorMonomial`.
-/

noncomputable section

open Matrix Finset
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct ComplexPermutation
open Langlands.LocalFactor.Archimedean

variable {n : ℕ}

theorem permUnitary_mul_symm (σ : Equiv.Perm (Fin n)) :
    permUnitary σ * permUnitary σ.symm = 1 := by
  apply Subtype.ext
  change Equiv.Perm.permMatrix ℂ σ * Equiv.Perm.permMatrix ℂ σ.symm = 1
  rw [← Matrix.permMatrix_mul]
  have : (σ.symm : Equiv.Perm (Fin n)) * σ = 1 := by
    ext i; simp [Equiv.Perm.mul_apply]
  rw [this, Matrix.permMatrix_one]

/-- A lowest `U(n)`-type vector for the rearrangement `σ`. -/
def IsLowestVector (ds : List ComplexCharacterData) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℕ)
    (e : ℤ) (f : SF n ds) : Prop :=
  ∀ κ : Matrix.unitaryGroup (Fin n) ℂ, (f : Langlands.GeneralLinear n ℂ → ℂ)
    (Unitary.toUnits κ) = minorMonomial c e
      (((permUnitary σ * κ : Matrix.unitaryGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)

/-- The rearrangement map `X(d) → X(a)` for `a ∘ σ = d`, along an equality of lists. -/
theorem exists_rearrange (d : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n))
    (A : List ComplexCharacterData) (hA : (List.ofFn fun k => d (σ.symm k)) = A) :
    ∃ Φ : SF n (List.ofFn d) →ₗ[ℂ] SF n A, Function.Injective Φ ∧
      (∀ k f, Φ (complexStandardRep n (List.ofFn d) k f) = complexStandardRep n A k (Φ f)) ∧
      ∀ f κ, (Φ f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits (permUnitary σ * κ)) := by
  subst hA
  exact ⟨permKMap d σ, permKMap_injective d σ, complexStandardRep_permKMap d σ,
    permKMap_apply_unitary d σ⟩

/-- **Multiplicity one along equivariant maps.** -/
theorem exists_smul_of_equivariant (a b : Fin n → ComplexCharacterData)
    (σa σb : Equiv.Perm (Fin n)) (hab : ∀ i, a (σa i) = b (σb i)) (c : Fin n → ℕ) (e : ℤ)
    (hw : ∀ i, (a (σa i)).weight = minorWeight c e i)
    (fA : SF n (List.ofFn a)) (hfA : IsLowestVector (List.ofFn a) σa c e fA)
    (fB : SF n (List.ofFn b)) (hfB : IsLowestVector (List.ofFn b) σb c e fB)
    (S : SF n (List.ofFn a) →ₗ[ℂ] SF n (List.ofFn b))
    (hS : ∀ k f, S (complexStandardRep n (List.ofFn a) k f) =
      complexStandardRep n (List.ofFn b) k (S f)) :
    ∃ α : ℂ, S fA = α • fB := by
  set d : Fin n → ComplexCharacterData := fun i => a (σa i) with hd
  obtain ⟨f₀, hf₀⟩ := exists_minorMonomial_vector d c e hw
  -- `Φ : X(d) → X(a)` and `Ψ : X(b) → X(d)`
  obtain ⟨Φ, -, hΦ, hΦv⟩ := exists_rearrange d σa (List.ofFn a)
    (by congr 1; funext k; simp [hd])
  obtain ⟨Ψ, hΨinj, hΨ, hΨv⟩ := exists_rearrange b σb.symm (List.ofFn d)
    (by congr 1; funext k; simp [hd, hab])
  -- `Φ f₀ = fA` and `Ψ fB = f₀`
  have hΦf : Φ f₀ = fA := SF.ext_unitary fun κ => by rw [hΦv, hf₀, hfA]
  have hΨf : Ψ fB = f₀ := SF.ext_unitary fun κ => by
    rw [hΨv, hfB, hf₀, ← mul_assoc, permUnitary_mul_symm, one_mul]
  -- the endomorphism `E = Ψ ∘ S ∘ Φ` of `X(d)`
  obtain ⟨α, hα⟩ := exists_smul_of_minorMonomial c e f₀ hf₀ (Ψ ∘ₗ S ∘ₗ Φ) fun k f => by
    simp only [LinearMap.comp_apply, hΦ, hS, hΨ]
  refine ⟨α, hΨinj ?_⟩
  simp only [LinearMap.comp_apply, hΦf] at hα
  rw [hα, map_smul, hΨf]

end Langlands.Archimedean.LowestKType
