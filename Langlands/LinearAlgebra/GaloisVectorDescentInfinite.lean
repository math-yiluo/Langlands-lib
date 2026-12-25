import Langlands.LinearAlgebra.GaloisVectorDescent
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic

/-! # Matrix Hilbert 90 for locally constant cocycles of a Galois group -/

noncomputable section

universe u w

namespace Langlands.LinearAlgebra.GaloisVectorDescent

open Matrix IntermediateField

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
variable {n : Type w} [Fintype n] [DecidableEq n]

/-- Hilbert 90 for `GL_n` over a possibly infinite Galois extension: a locally constant
matrix cocycle of the Krull-topologized Galois group satisfies `c σ * σ(P) = P` for some
invertible `P`. -/
theorem exists_matrix_coboundary_of_isLocallyConstant (c : Gal(K/k) → Matrix n n K)
    (hlc : IsLocallyConstant c) (hc1 : c 1 = 1)
    (hc : ∀ σ τ, c (σ * τ) = c σ * (c τ).map σ) :
    ∃ P : GL n K, ∀ σ, c σ * (P : Matrix n n K).map σ = P := by
  classical
  have hU : {σ : Gal(K/k) | c σ = 1} ∈ nhds (1 : Gal(K/k)) :=
    (hlc.isOpen_fiber 1).mem_nhds hc1
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hU
  let E : IntermediateField k K := F.toIntermediateField
  have hN (τ : Gal(K/k)) (hτ : τ ∈ E.fixingSubgroup) : c τ = 1 := hF hτ
  have hright (σ τ : Gal(K/k)) (hτ : τ ∈ E.fixingSubgroup) : c (σ * τ) = c σ := by
    rw [hc, hN τ hτ, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hnormal : E.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois E).mpr F.isGalois
  have hfix (σ τ : Gal(K/k)) (hτ : τ ∈ E.fixingSubgroup) : (c σ).map τ = c σ := by
    have h1 : c (τ * σ) = (c σ).map τ := by rw [hc, hN τ hτ, Matrix.one_mul]
    have h2 : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
    have hmem : σ⁻¹ * τ * σ ∈ E.fixingSubgroup := by
      simpa using hnormal.conj_mem τ hτ σ⁻¹
    rw [← h1, h2, hright σ _ hmem]
  have hentry (σ : Gal(K/k)) (i j : n) : c σ i j ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro τ hτ
    exact congrFun (congrFun (hfix σ τ hτ) i) j
  let r : Gal(K/k) →* (E ≃ₐ[k] E) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective K
  let s : (E ≃ₐ[k] E) → Gal(K/k) := Function.surjInv hr
  have hrs (ρ : E ≃ₐ[k] E) : r (s ρ) = ρ := Function.surjInv_eq hr ρ
  let φ : E →+* K := algebraMap E K
  have hmapσ (σ : Gal(K/k)) (A : Matrix n n E) : (A.map (r σ)).map φ = (A.map φ).map σ := by
    ext i j
    exact AlgEquiv.restrictNormal_commutes σ E (A i j)
  have hsame (σ σ' : Gal(K/k)) (h : r σ = r σ') : c σ = c σ' := by
    have hmem : σ⁻¹ * σ' ∈ E.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker E, MonoidHom.mem_ker, map_mul, map_inv]
      change (r σ)⁻¹ * r σ' = 1
      rw [h, inv_mul_cancel]
    rw [← hright σ _ hmem, mul_inv_cancel_left]
  let H : Subgroup (E ≃ₐ[k] E) := ⊤
  let d : H → Matrix n n E := fun ρ => Matrix.of fun i j => ⟨c (s ρ.1) i j, hentry _ i j⟩
  have hd (ρ : H) (σ : Gal(K/k)) (h : r σ = ρ.1) : (d ρ).map φ = c σ := by
    ext i j
    change c (s ρ.1) i j = c σ i j
    rw [hsame (s ρ.1) σ (by rw [hrs, h])]
  have hdinj : Function.Injective (fun A : Matrix n n E => A.map φ) := by
    intro A B h
    exact Matrix.ext fun i j => Subtype.val_injective (congrFun (congrFun h i) j)
  have hd1 : d 1 = 1 := by
    apply hdinj
    change (d 1).map φ = (1 : Matrix n n E).map φ
    rw [hd 1 1 (map_one r), Matrix.map_one _ (map_zero _) (map_one _), hc1]
  have hdmul (ρ₁ ρ₂ : H) : d (ρ₁ * ρ₂) = d ρ₁ * (d ρ₂).map ρ₁.val := by
    apply hdinj
    change (d (ρ₁ * ρ₂)).map φ = (d ρ₁ * (d ρ₂).map ρ₁.val).map φ
    have h₁ : (d ρ₂).map ρ₁.val = (d ρ₂).map (r (s ρ₁.val)) := by rw [hrs]
    rw [Matrix.map_mul, h₁, hmapσ, hd ρ₁ (s ρ₁.1) (hrs _), hd ρ₂ (s ρ₂.1) (hrs _),
      hd (ρ₁ * ρ₂) (s ρ₁.1 * s ρ₂.1) (by rw [map_mul, hrs, hrs]; rfl), hc]
  obtain ⟨P, hP⟩ := exists_matrix_coboundary H d hd1 hdmul
  refine ⟨Units.map φ.mapMatrix.toMonoidHom P, fun σ => ?_⟩
  have hP' : ((Units.map φ.mapMatrix.toMonoidHom P : GL n K) : Matrix n n K) =
      (P : Matrix n n E).map φ := rfl
  rw [hP', ← hd ⟨r σ, trivial⟩ σ rfl, ← hmapσ, ← Matrix.map_mul]
  exact congrArg (fun A : Matrix n n E => A.map φ) (hP ⟨r σ, trivial⟩)

end Langlands.LinearAlgebra.GaloisVectorDescent
