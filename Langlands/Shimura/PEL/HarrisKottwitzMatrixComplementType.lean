import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors
import Langlands.Representation.Induction.CarayolExhaustion
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct

/-! # A compact complement type in a signature matrix representation -/

noncomputable section

open Langlands.Archimedean MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "K" => harrisUnitaryCompact n I d
local notation "J" => harrisMatrixCompactComplement n d
local notation "A" => (I → Matrix (Fin n) (Fin n) ℂ)

private def ambientCoordinates : A ≃ₗ[ℂ] (I × Fin n × Fin n → ℂ) where
  toFun m p := m p.1 p.2.1 p.2.2
  invFun v i a b := v (i, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def compactMatrixRep : Representation ℂ K (I × Fin n × Fin n → ℂ) :=
  (ambientCoordinates n (I := I)).conjRingEquiv.toMonoidHom.comp
    ((Algebra.lmul ℂ A).toMonoidHom.comp
      ((Units.coeHom A).comp ((HarrisUnitaryGroup n I d).subtype.comp (K).subtype)))

private theorem compactMatrixRep_apply (k : K) (v : I × Fin n × Fin n → ℂ) :
    compactMatrixRep n d k v =
      ambientCoordinates n (k.val.val.val * (ambientCoordinates n (I := I)).symm v) :=
  rfl

private theorem compactMatrixRep_injective : Function.Injective (compactMatrixRep n d) := by
  intro k k' h
  have hv := LinearMap.congr_fun h (ambientCoordinates n (I := I) 1)
  simp only [compactMatrixRep_apply, LinearEquiv.symm_apply_apply, mul_one] at hv
  exact Subtype.ext (Subtype.ext (Units.ext ((ambientCoordinates n (I := I)).injective hv)))

private theorem continuous_compactMatrixRep [Fintype I] (v : I × Fin n × Fin n → ℂ) :
    Continuous fun k : K => compactMatrixRep n d k v := by
  have hk : Continuous fun k : K => (k.val.val.val : A) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  simp_rw [compactMatrixRep_apply]
  exact (ambientCoordinates n (I := I)).toLinearMap.continuous_of_finiteDimensional.comp
    (hk.mul continuous_const)

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d)

local notation "κ" => harrisMatrixCompactAction n I d R.action
local notation "Vfin" => (FiniteVectors.subrepresentation κ).toSubmodule
local notation "ρJ" => normCompactRepresentation J R.action

private theorem dense_harrisMatrixCompactFinite [Fintype I] : Dense (Vfin : Set R.Space) := by
  let _ : CompactSpace K := compactSpace_harrisUnitaryCompact n I d
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  exact dense_normCompactFinite_of_dense_weights R.action R.continuous_action K haar
    (Langlands.CompactRepresentativeWeights.dense_finiteWeights (compactMatrixRep n d)
      (continuous_compactMatrixRep n d) (compactMatrixRep_injective n d))

/-- Every signature matrix Hilbert realization contains a nonzero finite-dimensional
irreducible complement subrepresentation inside its full compact-finite space. -/
theorem exists_harrisMatrixComplementAtom [Finite I] :
    ∃ X : Subrepresentation ρJ, IsAtom X ∧ FiniteDimensional ℂ X.toSubmodule ∧ X.toSubmodule ≤ Vfin := by
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Nontrivial R.Space := R.irreducible.1
  have hfin : Vfin ≠ ⊥ := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : R.Space)
    have hc := dense_harrisMatrixCompactFinite n d R v
    rw [he, Submodule.bot_coe, closure_singleton, Set.mem_singleton_iff] at hc
    exact hv hc
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfin
  let S := FiniteVectors.orbitSubrepresentation (ρJ) v
  have hSle : S.toSubmodule ≤ FiniteVectors.orbitSpan (κ) v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan (κ)
      ⟨c.val, harrisMatrixCompactComplement_le n d c.property⟩ v
  let _ : Module.Finite ℂ (FiniteVectors.orbitSpan (κ) v) := hv
  let _ : FiniteDimensional ℂ S.toSubmodule := Submodule.finiteDimensional_of_le hSle
  have hS : S ≠ ⊥ := by
    intro hbot
    have hs : v ∈ S.toSubmodule := FiniteVectors.self_mem_orbitSpan (ρJ) v
    rw [hbot] at hs
    change v ∈ (⊥ : Submodule ℂ R.Space) at hs
    exact hvne (by simpa using hs)
  obtain ⟨X, hXS, hX⟩ := Langlands.Induction.Carayol.exists_isAtom_le S hS
  change X.toSubmodule ≤ S.toSubmodule at hXS
  refine ⟨X, hX, Submodule.finiteDimensional_of_le hXS, hXS.trans (hSle.trans ?_)⟩
  exact FiniteVectors.orbitSpan_le (κ) v (FiniteVectors.subrepresentation κ) hv

/-- A unitary signature-matrix Hilbert realization contains a continuous
irreducible unitary matrix type of the compact complement with nonzero multiplicity. -/
def HarrisMatrixComplementTypeStatement [Finite I] : Prop :=
  (∀ (g : U) (x y : R.Space), ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∃ (m : ℕ) (τ : J →* Matrix (Fin m) (Fin m) ℂ), Continuous τ ∧
      (∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      Nontrivial (multiplicitySpace R.action J τ)

theorem harrisMatrixComplementType_statement [Finite I] :
    HarrisMatrixComplementTypeStatement n d R := by
  intro hR
  obtain ⟨X, hX, hXfinite, _⟩ := exists_harrisMatrixComplementAtom n d R
  let _ : FiniteDimensional ℂ X.toSubmodule := hXfinite
  let m := Module.finrank ℂ X.toSubmodule
  let b := stdOrthonormalBasis ℂ X.toSubmodule
  have hstab (c : J) (v : R.Space) (hv : v ∈ X.toSubmodule) : R.action c.val v ∈ X.toSubmodule :=
    X.apply_mem_toSubmodule c hv
  let τ := subspaceMatrixHom R.action J b hstab
  refine ⟨m, τ, ?_, subspaceMatrixHom_mem_unitaryGroup b hstab (fun c => hR c.val), ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    change Continuous fun c : J => ⟪(b i : R.Space), R.action c.val (b j : R.Space)⟫_ℂ
    exact continuous_const.inner (R.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))
  · apply subspaceMatrixHom_irreducible b hstab
    intro W hWX hW
    let Y : Subrepresentation (ρJ) :=
      { toSubmodule := W
        apply_mem_toSubmodule := fun c v hv => hW c v hv }
    rcases hX.le_iff.mp (show Y ≤ X from hWX) with he | he
    · exact Or.inl (congrArg Subrepresentation.toSubmodule he)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule he)
  · have hXne : X.toSubmodule ≠ ⊥ := fun he => hX.ne_bot (Subrepresentation.toSubmodule_injective he)
    let _ : Nontrivial X.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hXne
    have hm : 0 < m := Module.finrank_pos
    let i : Fin m := ⟨0, hm⟩
    let x : multiplicitySpace R.action J τ :=
      ⟨WithLp.toLp 2 fun j => (b j : R.Space),
        mem_multiplicitySpace_of_intertwining b hstab LinearMap.id fun _ _ _ => rfl⟩
    refine ⟨⟨x, 0, fun he => ?_⟩⟩
    have hi := congrArg (fun y : multiplicitySpace R.action J τ => y.val i) he
    exact b.orthonormal.ne_zero i (Subtype.ext hi)

end Langlands.Shimura.KottwitzReal
