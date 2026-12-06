import Langlands.Algebra.ProductLieEnveloping
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction

/-! # The enveloping centre under conjugation in products of matrix algebras -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open InfinitesimalCharacter (envMap envMap_id)
open ComplexGenericLarge (conjLieB conjLieB_apply pairHom pairHom_zero
  pairFixesCenter_of_det_ne_zero)
open Langlands.Algebra.LieEnvelopingEquiv (map_generator enveloping enveloping_generator center)
open Langlands.Algebra.ProductLieEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "env" => Langlands.Algebra.LieEnvelopingEquiv.map

private theorem env_comp_equivariant {A B : Type*} [LieRing A] [LieAlgebra ℂ A]
    [LieRing B] [LieAlgebra ℂ B] (f : A →ₗ⁅ℂ⁆ B)
    (a : A →ₗ⁅ℂ⁆ A) (b : B →ₗ⁅ℂ⁆ B) (h : b.comp f = f.comp a) (z : U A) :
    envMap b (env f z) = env f (envMap a z) := by
  have he : (env b).comp (env f) = (env f).comp (env a) := by
    rw [map_comp, map_comp, h]
  exact DFunLike.congr_fun he z

private theorem envMap_conj_matrix {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {z : U (Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Z _) : envMap (conjLieB u) z = z := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let p := (Pi.evalAlgHom ℂ (fun _ : Fin 2 => M) 0).toLieHom
  let w : (Fin 2 → M)ˣ := Units.map (pairHom (n := n)).toMonoidHom u
  let i : M →ₗ⁅ℂ⁆ (Fin 2 → M) := lieSingle 0
  have hi : p.comp i = LieHom.id := by
    apply LieHom.ext
    intro x
    change (lieSingle (K := ℂ) (0 : Fin 2) x) 0 = x
    rw [lieSingle_apply]
    exact @Pi.single_eq_same _ _ _ (fun a b => Classical.propDecidable (a = b)) _ _
  have hw : (conjLieB u).comp p = p.comp (conjLieB w) := by
    apply LieHom.ext
    intro x
    have h_inv : (↑(w⁻¹) : Fin 2 → M) 0 = (↑(u⁻¹) : M) := by
      change (↑((Units.map (pairHom (n := n)).toMonoidHom) u)⁻¹ : Fin 2 → M) 0 = _
      rw [← map_inv]
      exact pairHom_zero _
    change conjLieB u (x 0) = (conjLieB w x) 0
    rw [conjLieB_apply, conjLieB_apply]
    change (↑u : M) * x 0 * (↑(u⁻¹) : M) = (↑w : Fin 2 → M) 0 * x 0 * (↑(w⁻¹) : Fin 2 → M) 0
    rw [h_inv]
    rw [show (↑w : Fin 2 → M) 0 = (↑u : M) from pairHom_zero _]
  have hz' : env i z ∈ Z (U (Fin 2 → M)) := (singleCenter 0 ⟨z, hz⟩).property
  have fix := pairFixesCenter_of_det_ne_zero (↑u : M)
    ((Matrix.isUnit_iff_isUnit_det (↑u : M)).1 u.isUnit).ne_zero w rfl (env i z) hz'
  have hpi : env p (env i z) = z := by
    have h : (env p).comp (env i) = AlgHom.id ℂ (U M) := by
      rw [map_comp, hi]
      exact envMap_id
    exact DFunLike.congr_fun h z
  exact (congrArg (envMap (conjLieB u)) hpi.symm).trans
    ((env_comp_equivariant p (conjLieB w) (conjLieB u) hw (env i z)).trans
      ((congrArg (env p) fix).trans hpi))

private theorem envMap_conj_matrixPi {n : ℕ} {I : Type*} [Fintype I]
    (u : (I → Matrix (Fin n) (Fin n) ℂ)ˣ)
    {z : U (I → Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Z _) :
    envMap (conjLieB u) z = z := by
  classical
  let M := Matrix (Fin n) (Fin n) ℂ
  let f := envMap (conjLieB u)
  let S := f.equalizer (AlgHom.id ℂ (U (I → M)))
  change z ∈ S
  apply pi_center_le.trans _ hz
  apply iSup_le
  intro i
  rintro _ ⟨v, hv, rfl⟩
  let ui := Units.map (Pi.evalAlgHom ℂ (fun _ : I => M) i).toMonoidHom u
  let p : M →ₗ⁅ℂ⁆ (I → M) := lieSingle i
  have hi : (conjLieB u).comp p = p.comp (conjLieB ui) := by
    apply LieHom.ext
    intro x
    funext j
    change (conjLieB u (Pi.single i x : I → M)) j = (Pi.single i (conjLieB ui x) : I → M) j
    rw [conjLieB_apply, conjLieB_apply]
    by_cases h : j = i
    · subst j
      simp only [Pi.mul_apply, Pi.single_eq_same]
      rfl
    · simp [Pi.mul_apply, Pi.single_eq_of_ne h]
  change envMap (conjLieB u) (env p v) = env p v
  rw [env_comp_equivariant p (conjLieB ui) (conjLieB u) hi, envMap_conj_matrix ui hv]

/-- Every unit of the product of a scalar algebra and a finite family of complex matrix algebras
fixes the full enveloping centre by conjugation. -/
theorem envMap_conj_matrixProd {n : ℕ} {I : Type*} [Fintype I]
    (u : (ℂ × (I → Matrix (Fin n) (Fin n) ℂ))ˣ)
    {z : U (ℂ × (I → Matrix (Fin n) (Fin n) ℂ))} (hz : z ∈ Z _) :
    envMap (conjLieB u) z = z := by
  let B := I → Matrix (Fin n) (Fin n) ℂ
  let i₁ := LieHom.inl ℂ ℂ B
  let i₂ := LieHom.inr ℂ ℂ B
  let u₂ := Units.map (AlgHom.snd ℂ ℂ B).toMonoidHom u
  let f := envMap (conjLieB u)
  let S := f.equalizer (AlgHom.id ℂ (U (ℂ × B)))
  change z ∈ S
  refine prod_center_le_sup.trans (sup_le ?_ ?_) hz
  · rintro _ ⟨v, -, rfl⟩
    have h : (conjLieB u).comp i₁ = i₁.comp LieHom.id := by
      apply LieHom.ext
      intro c
      rw [LieHom.comp_apply, LieHom.comp_apply, LieHom.id_apply, conjLieB_apply]
      apply Prod.ext
      · change (↑u : ℂ × B).1 * c * (↑(u⁻¹) : ℂ × B).1 = c
        have hmul := congrArg Prod.fst (Units.mul_inv u)
        change (↑u : ℂ × B).1 * (↑(u⁻¹) : ℂ × B).1 = 1 at hmul
        rw [mul_comm _ c, mul_assoc, hmul, mul_one]
      · change (↑u : ℂ × B).2 * 0 * (↑(u⁻¹) : ℂ × B).2 = 0
        rw [mul_zero, zero_mul]
    change envMap (conjLieB u) (env i₁ v) = env i₁ v
    rw [env_comp_equivariant i₁ LieHom.id (conjLieB u) h, envMap_id, AlgHom.id_apply]
  · rintro _ ⟨v, hv, rfl⟩
    have h : (conjLieB u).comp i₂ = i₂.comp (conjLieB u₂) := by
      apply LieHom.ext
      intro x
      rw [LieHom.comp_apply, LieHom.comp_apply, conjLieB_apply, conjLieB_apply]
      apply Prod.ext
      · change (↑u : ℂ × B).1 * 0 * (↑(u⁻¹) : ℂ × B).1 = 0
        rw [mul_zero, zero_mul]
      · rfl
    change envMap (conjLieB u) (env i₂ v) = env i₂ v
    rw [env_comp_equivariant i₂ (conjLieB u₂) (conjLieB u) h, envMap_conj_matrixPi u₂ hv]

/-- Transport pointwise adjoint invariance of the centre through a Lie chart with scalar and
matrix coordinates. -/
theorem envMap_fixes_center_of_matrixChart {L I : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Fintype I] {n : ℕ} (φ : L ≃ₗ⁅ℂ⁆ (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))
    (a : L →ₗ⁅ℂ⁆ L) (u : (ℂ × (I → Matrix (Fin n) (Fin n) ℂ))ˣ)
    (h : ∀ x, φ (a x) = conjLieB u (φ x)) {z : U L} (hz : z ∈ Z _) :
    envMap a z = z := by
  let e := enveloping φ
  apply e.injective
  change env φ.toLieHom (envMap a z) = env φ.toLieHom z
  rw [← env_comp_equivariant φ.toLieHom a (conjLieB u) (LieHom.ext fun x => (h x).symm)]
  exact envMap_conj_matrixProd u (center e ⟨z, hz⟩).property

end Langlands.Archimedean
