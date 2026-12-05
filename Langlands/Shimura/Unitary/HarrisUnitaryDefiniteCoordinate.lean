import Langlands.Representation.FiniteProductTensor
import Langlands.Shimura.Unitary.HarrisUnitaryCompactCoordinates

/-! # The definite coordinates of a Harris unitary coefficient representation -/

noncomputable section

open Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}
set_option hygiene false in
local notation "B" => Matrix (Fin n) (Fin n) ℂ
set_option hygiene false in
local notation "e" => harrisCompactCoordinates (n := n) (d := d)

/-- Insert an element at the definite coordinate `i` and the identity at every other place. -/
def harrisDefiniteFactorInclusion (i : J) : D →* Kc :=
  (e).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : J => D) i)

theorem harrisCompactCoordinates_definiteInclusion (i : J) (u : D) :
    e (harrisDefiniteFactorInclusion i u) = Pi.mulSingle i u :=
  (e).apply_symm_apply _

theorem harrisDefiniteFactorInclusion_matrix (i : J) (u : D) (j : I) :
    (((harrisDefiniteFactorInclusion i u : Kc) : G₀).val.val : I → B) j =
      Pi.mulSingle (M := fun _ : I => B) (i : I) (matrixOf (u : ComplexGroup n)) j := by
  by_cases hj : j = d
  · subst j
    rw [Pi.mulSingle_eq_of_ne i.property.symm]
    exact mem_harrisFactorComplement_iff.mp (harrisDefiniteFactorInclusion i u).property
  · let k : J := ⟨j, hj⟩
    have h := harrisCompactCoordinates_matrix (harrisDefiniteFactorInclusion i u) k
    rw [harrisCompactCoordinates_definiteInclusion] at h
    change matrixOf (Pi.mulSingle (M := fun _ : J => D) i u k : ComplexGroup n) = _ at h
    rw [← h]
    by_cases hji : j = (i : I)
    · have hki : k = i := Subtype.ext hji
      rw [hki, Pi.mulSingle_eq_same, hji, Pi.mulSingle_eq_same]
    · have hki : k ≠ i := fun hki => hji (congrArg Subtype.val hki)
      rw [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hji]
      rfl

/-- Inclusion of a definite coordinate carries entrywise tangents to the corresponding
single-coordinate Lie inclusion. -/
theorem isHarrisUnitaryTangent_definiteInclusion (i : J) {γ : ℝ → D} {X : MatrixAlgebra n}
    (hγ : IsUnitaryTangent (compactInvolution n) γ X) :
    IsHarrisUnitaryTangent (fun t => (harrisDefiniteFactorInclusion i (γ t) : Kc).val)
      (harrisFactorLieInclusion n (i : I) (HarrisUnitaryLieAlgebra.mk X)) := by
  refine ⟨?_, fun j a b => ?_⟩
  · change ((harrisDefiniteFactorInclusion i (γ 0) : Kc) : G₀) = 1
    simp only [hγ.1, map_one, Subgroup.coe_one]
  by_cases hj : j = (i : I)
  · subst j
    simpa only [harrisDefiniteFactorInclusion_matrix, Pi.mulSingle_eq_same,
      harrisFactorLieInclusion_matrices, Pi.single_eq_same,
      HarrisUnitaryLieAlgebra.matrices_mk] using hγ.2 a b
  · have hconst : (fun t =>
        (((harrisDefiniteFactorInclusion i (γ t) : Kc) : G₀).val.val : I → B) j a b) =
        fun _ => (1 : B) a b := by
      funext t
      rw [harrisDefiniteFactorInclusion_matrix, Pi.mulSingle_eq_of_ne hj]
    rw [hconst, harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hj, Matrix.zero_apply]
    exact hasDerivAt_const _ _

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ G₀ W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- The differential identity restricts to each definite unitary group. -/
theorem IsHarrisUnitaryDifferential.definiteFactor (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (i : J) :
    IsUnitaryDifferential (compactInvolution n)
      (ξK.comp ((harrisFactorComplement n d).subtype.comp (harrisDefiniteFactorInclusion i)))
      (ξ.comp (harrisFactorLieInclusion n (i : I))) := by
  intro γ X hγ w ℓ
  exact hξ _ _ (isHarrisUnitaryTangent_definiteInclusion i hγ) w ℓ

/-- An irreducible complementary coefficient type admits an equivariant tensor presentation
by irreducible representations of the definite unitary groups. -/
theorem exists_harrisCompactTensorEquiv [Fintype I] [FiniteDimensional ℂ W]
    (M : Subrepresentation (harrisFactorComplementRep ξK)) (hM : IsAtom M) :
    ∃ (τ : J → FDRep ℂ D), (∀ i, Representation.IsIrreducible (τ i).ρ) ∧
      ∃ T : (⨂[ℂ] i, (τ i : Type)) ≃ₗ[ℂ] M.toSubmodule,
        ∀ c : Kc, T.conj (PiTensorProduct.map fun i => (τ i).ρ (e c i)) = M.toRepresentation c := by
  let ρ : Representation ℂ (J → D) M.toSubmodule :=
    M.toRepresentation.comp (e).symm.toMonoidHom
  have hM' := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom M hM
  have hsurj : ∀ c : Kc, ∃ x : J → D, M.toRepresentation c = ρ x := by
    intro c
    refine ⟨e c, ?_⟩
    change M.toRepresentation c = M.toRepresentation ((e).symm (e c))
    rw [(e).symm_apply_apply]
  let : ρ.IsIrreducible :=
    (Clifford.isIrreducible_comp_iff M.toRepresentation (e).symm.toMonoidHom hsurj).mpr hM'
  obtain ⟨τ, hτ, T, hT⟩ := exists_finiteProductTensorEquiv ρ
  refine ⟨τ, hτ, T, fun c => (hT (e c)).trans ?_⟩
  change M.toRepresentation ((e).symm (e c)) = M.toRepresentation c
  rw [(e).symm_apply_apply]

end Langlands.Shimura
