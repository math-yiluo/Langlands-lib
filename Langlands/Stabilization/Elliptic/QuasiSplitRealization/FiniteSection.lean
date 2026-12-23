import Langlands.Endoscopy.Generic.Parameter
import Langlands.Weil.Representation.ContinuityProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.Galois.Profinite

/-! # Factoring the matrix part of a Galois section -/

noncomputable section

open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Topology Matrix.Norms.Operator

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

/-- Each individual lift normalizes the matrix kernel. -/
theorem mem_normalizer_dual {Γ : Type} [Group Γ] {L : MatrixLGroup Γ}
    {g : ComplexGL L.n} {σ : Γ} (hg : (g, σ) ∈ L.group) :
    g ∈ Subgroup.normalizer (L.dual : Set (ComplexGL L.n)) := by
  have conj {x : ComplexGL L.n} {τ : Γ} (hx : (x, τ) ∈ L.group)
      {y : ComplexGL L.n} (hy : y ∈ L.dual) : x * y * x⁻¹ ∈ L.dual := by
    change (y, (1 : Γ)) ∈ L.group at hy
    change (x * y * x⁻¹, (1 : Γ)) ∈ L.group
    simpa using L.group.mul_mem (L.group.mul_mem hx hy) (L.group.inv_mem hx)
  intro y
  refine ⟨fun hy => conj hg hy, fun hy => ?_⟩
  simpa [mul_assoc] using conj (x := g⁻¹) (τ := σ⁻¹) (L.group.inv_mem hg) hy

/-- The homomorphism to the matrix normalizer given by a section. -/
def normalizingSection {Γ : Type} [Group Γ] (L : MatrixLGroup Γ)
    (s : Γ →* ComplexGL L.n) (hs : ∀ τ : Γ, (s τ, τ) ∈ L.group) :
    Γ →* Subgroup.normalizer (L.dual : Set (ComplexGL L.n)) :=
  s.codRestrict _ (fun τ => mem_normalizer_dual (hs τ))

variable {F : Type} [Field F] [CharZero F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- An action whose kernel contains a neighborhood of the identity factors through
restriction to a finite Galois subfield. -/
theorem exists_finiteStage {A : Type} [Group A] (s : Γ →* A)
    (hs : (s.ker : Set Γ) ∈ 𝓝 (1 : Γ)) :
    ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (t : Gal(K/F) →* A),
      ∀ τ : Γ, t (τ.restrictNormal K) = s τ := by
  obtain ⟨K, hK⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hs
  let r : Γ →* Gal(K/F) := AlgEquiv.restrictNormalHom K.toIntermediateField
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective
    (F := F) (K₁ := ↥K) (AlgebraicClosure F)
  have hk : r.ker ≤ s.ker := by
    unfold r
    rw [IntermediateField.restrictNormalHom_ker]
    exact hK
  exact ⟨K, r.liftOfSurjective hr ⟨s, hk⟩,
    r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨s, hk⟩⟩

/-- The matrix part of a continuous homomorphic section factors through a finite
Galois group with values in the normalizer of the given dual group. -/
theorem exists_finiteSection (L : MatrixLGroup Γ) (s : Γ →* ComplexGL L.n)
    (hc : Continuous s) (hs : ∀ τ : Γ, (s τ, τ) ∈ L.group) :
    ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F))
      (t : Gal(K/F) →* Subgroup.normalizer (L.dual : Set (ComplexGL L.n))),
      ∀ τ : Γ, (t (τ.restrictNormal K)).val = s τ := by
  let f : Γ →* Matrix (Fin L.n) (Fin L.n) ℂ := (Units.coeHom _).comp s
  have hf : Continuous f := Units.continuous_val.comp hc
  let B := {τ | ‖f τ - 1‖ < (1 / 2 : ℝ)}
  have hB : B ∈ 𝓝 (1 : Γ) := by
    apply (isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds
    simp
  obtain ⟨K, hK⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois B).mp hB
  let t := normalizingSection L s hs
  have ht : (t.ker : Set Γ) ∈ 𝓝 (1 : Γ) := by
    apply (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mpr
    refine ⟨K, fun τ hτ => ?_⟩
    apply Subtype.ext
    exact Units.ext (Langlands.Weil.eq_one_of_small_submonoid (K.fixingSubgroup.toSubmonoid.map f)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (hK hγ).le) _ ⟨τ, hτ, rfl⟩)
  obtain ⟨E, u, hu⟩ := exists_finiteStage t ht
  exact ⟨E, u, fun τ => congrArg Subtype.val (hu τ)⟩

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
