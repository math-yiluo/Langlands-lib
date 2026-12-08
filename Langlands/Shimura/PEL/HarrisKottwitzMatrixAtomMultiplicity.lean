import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementType
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityPacket

/-! # The multiplicity representation attached to a compact-complement atom -/

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors
open scoped Classical InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  (R : HarrisMatrixRealRepresentation.{u,h} n I d)

local notation "J" => harrisMatrixCompactComplement n d
local notation "incL" => harrisFactorLieInclusion n d
local notation "ρJ" => normCompactRepresentation J R.action

section Atom

variable (X : Subrepresentation (normCompactRepresentation
  (harrisMatrixCompactComplement n d) R.action)) [FiniteDimensional ℂ X.toSubmodule]

local notation "X₀" => X.toSubmodule
local notation "m" => Module.finrank ℂ ↥X.toSubmodule
local notation "b" => stdOrthonormalBasis ℂ ↥X.toSubmodule

/-- The compact-complement action on the orthonormal coordinates of a finite-dimensional
subrepresentation. -/
def harrisMatrixAtomType : J →* Matrix (Fin m) (Fin m) ℂ :=
  subspaceMatrixHom R.action J b (fun c _ hv => X.apply_mem_toSubmodule c hv)

local notation "τ" => harrisMatrixAtomType n d R X

theorem continuous_harrisMatrixAtomType : Continuous τ := by
  apply continuous_matrix
  intro i j
  change Continuous fun c : J => ⟪(b i : R.Space), R.action c.val (b j : R.Space)⟫_ℂ
  exact continuous_const.inner (R.continuous_action.comp
    (continuous_subtype_val.prodMk continuous_const))

theorem harrisMatrixAtomType_unitary
    (hu : ∀ (g : HarrisUnitaryGroup n I d) (x y : R.Space),
      ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (c : J) : τ c ∈ Matrix.unitaryGroup (Fin m) ℂ :=
  subspaceMatrixHom_mem_unitaryGroup b (fun c _ hv => X.apply_mem_toSubmodule c hv)
    (fun c => hu c.val) c

theorem harrisMatrixAtomType_irreducible (hA : IsAtom X) (W : Submodule ℂ (Fin m → ℂ))
    (hW : ∀ c v, v ∈ W → τ c *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine subspaceMatrixHom_irreducible b (fun c _ hv => X.apply_mem_toSubmodule c hv) ?_ W hW
  intro Y hYX hY
  let Z : Subrepresentation ρJ := ⟨Y, fun c v hv => hY c v hv⟩
  rcases hA.le_iff.mp (show Z ≤ X from hYX) with he | he
  · exact Or.inl (congrArg Subrepresentation.toSubmodule he)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule he)

theorem harrisMatrixAtomType_nontrivial (hA : IsAtom X) :
    Nontrivial (multiplicitySpace R.action J τ) := by
  let _ : Nontrivial X₀ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he => hA.ne_bot (Subrepresentation.toSubmodule_injective he))
  let i : Fin m := ⟨0, Module.finrank_pos⟩
  let x : multiplicitySpace R.action J τ :=
    ⟨WithLp.toLp 2 fun j => (b j : R.Space), mem_multiplicitySpace_of_intertwining b
      (fun c _ hv => X.apply_mem_toSubmodule c hv) LinearMap.id fun _ _ _ => rfl⟩
  refine ⟨⟨x, 0, fun he => ?_⟩⟩
  have hi := congrArg (fun y : multiplicitySpace R.action J τ => y.val i) he
  exact (b).orthonormal.ne_zero i (Subtype.ext hi)

/-- The distinguished-factor representation on the multiplicity space of a nonzero
irreducible compact-complement subrepresentation. -/
def harrisMatrixAtomMultiplicity (hA : IsAtom X)
    (hu : ∀ (g : HarrisUnitaryGroup n I d) (x y : R.Space),
      ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    HarrisMatrixRealRepresentation.{0,h} n Unit () :=
  harrisMatrixMultiplicityRepresentation n d R τ (continuous_harrisMatrixAtomType n d R X)
    hu (harrisMatrixAtomType_unitary n d R X hu) (harrisMatrixAtomType_irreducible n d R X hA)
    (harrisMatrixAtomType_nontrivial n d R X hA)

end Atom

/-- The scalar infinitesimal character at the distinguished place is inherited by
the compact-finite multiplicity vectors. -/
theorem hasCommonInfinitesimalCharacter_harrisMatrixMultiplicity
    {m : ℕ}
    (τ : J →* Matrix (Fin m) (Fin m) ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hξ : HasCommonInfinitesimalCharacter ξ R.lie) :
    HasCommonInfinitesimalCharacter (ξ.comp incL) (harrisMatrixMultiplicityLie n d R τ) := by
  intro z
  obtain ⟨c, hc, hcR⟩ := hasCommonInfinitesimalCharacter_harrisMatrixFactor n d hξ z
  refine ⟨c, hc, LinearMap.ext fun x => ?_⟩
  apply ext_finiteCoord (harrisMatrixUnitaryProduct_factors n d)
  intro i
  let f := finiteCoord (π := R.action) (τ := τ)
    (hcomm := harrisMatrixCompactComplement_commute n d) (harrisMatrixUnitaryProduct_factors n d) i
  exact (lift_intertwines (harrisMatrixMultiplicityLie n d R τ) (R.lie.comp incL)
    f (fun _ _ => rfl) z.val x).trans
      ((LinearMap.congr_fun hcR (f x)).trans (f.map_smul c x).symm)

end Langlands.Shimura.KottwitzReal
