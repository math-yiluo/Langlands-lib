import Langlands.Representation.RealReductive.CompactCartanVermaSpectrum
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Lowest-weight Verma modules for a compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
open private rho_neg_image from Langlands.Representation.RealReductive.CompactCartanShiftCasimir
open private lie_eq_complexCartanForm from Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The carrier of the Verma module generated in weight `lam + rho Δ` for
an element `X₀` defining the positive system `Δ`. -/
abbrev CompactCartanLowestVerma (Δ : Set W) (X₀ : 𝔱) (lam : W) :=
  U ⧸ vermaIdeal H (-Complex.I • R.complexCartanOne (-X₀)) (-R.complexCartanForm (lam + rho Δ))

/-- The Verma action in the opposite chamber. -/
def compactCartanLowestVermaAction (Δ : Set W) (X₀ : 𝔱) (lam : W) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (R.CompactCartanLowestVerma Δ X₀ lam) :=
  highestWeightVermaLieAction H (-Complex.I • R.complexCartanOne (-X₀))
    (R.complexCartanForm (lam + rho Δ))

/-- The generating vector of the lowest-weight Verma module. -/
def compactCartanLowestVermaUnit (Δ : Set W) (X₀ : 𝔱) (lam : W) :
    R.CompactCartanLowestVerma Δ X₀ lam :=
  (vermaIdeal H (-Complex.I • R.complexCartanOne (-X₀))
    (-R.complexCartanForm (lam + rho Δ))).mkQ (1 : U)

theorem compactCartanLowestVermaUnit_ne_zero (h𝔱 : R.IsCompactCartan 𝔱)
    (Δ : Set W) {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (lam : W) :
    R.compactCartanLowestVermaUnit Δ X₀ lam ≠ 0 := by
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  obtain ⟨B, -, -, -, -⟩ := R.exists_sortedWeightBasis h𝔱 (-X₀) hneg
  intro hw
  have hmem : algebraMap ℂ U 1 ∈ vermaIdeal H (-Complex.I • R.complexCartanOne (-X₀))
      (-R.complexCartanForm (lam + rho Δ)) := by
    rw [map_one]
    exact (Submodule.Quotient.mk_eq_zero _).mp hw
  rw [← B.basisVermaIdeal_eq (R.isLieAbelian_complexCartan h𝔱.1)] at hmem
  exact one_ne_zero (eq_zero_of_algebraMap_mem_basisVermaIdeal B.b B.w _ B.zero B.antitone
    B.lie_eq _ 1 hmem)

/-- The unit generates, has the shifted weight and is killed by negative roots. -/
theorem compactCartanLowestVermaAction_unit {X₀ : 𝔱} (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (lam : W) :
    let d := R.compactCartanLowestVermaAction Δ X₀ lam
    let m := R.compactCartanLowestVermaUnit Δ X₀ lam
    (∀ α ∈ Δ, ∀ Y ∈ R.cartanRootSpace 𝔱 (-α), d Y m = 0) ∧
      (∀ h : H, d h m = R.complexCartanForm (lam + rho Δ) h • m) ∧
      cyclicLieSubmodule d m = ⊤ := by
  let X := -Complex.I • R.complexCartanOne (-X₀)
  obtain ⟨hk, hw, hc⟩ := highestWeightVermaLieAction_unit H X (R.complexCartanForm (lam + rho Δ))
  refine ⟨?_, hw, hc⟩
  intro α hα Y hY
  rw [hΔX₀] at hα
  have hp : 0 < (R.complexCartanForm (-α) X).re := by
    simpa [X, map_smul, R.complexCartanForm_one, Complex.mul_re] using hα.2
  apply hk Y
  exact (le_iSup₂ (f := fun (ψ : H → ℂ) (_ : 0 < (ψ X).re) =>
      (LieModule.weightSpace (R := ℂ) («L» := H) L ψ : Submodule ℂ L))
    (R.complexCartanForm (-α)) hp)
    ((mem_weightSpace _ _).mpr (lie_eq_complexCartanForm R hY))

theorem positiveRootsOf_neg_eq_neg_image (h𝔱 : R.IsCompactCartan 𝔱) (X₀ : 𝔱) :
    R.positiveRootsOf 𝔱 (-X₀) = (Neg.neg : W → W) '' R.positiveRootsOf 𝔱 X₀ := by
  ext α
  constructor
  · intro hα
    refine ⟨-α, ⟨(compactCartanRootNegation R 𝔱 h𝔱 α hα.1).2, ?_⟩, neg_neg α⟩
    simpa only [LinearMap.neg_apply, map_neg] using hα.2
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨(compactCartanRootNegation R 𝔱 h𝔱 β hβ.1).2,
      by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hβ.2⟩

set_option maxHeartbeats 800000 in
/-- The opposite chamber changes the sign of the half-sum, so the resulting
Verma module has infinitesimal character at `lam`. -/
theorem compactCartanLowestVermaAction_central (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : W) (z : R.envelopingCenter) :
    UniversalEnvelopingAlgebra.lift ℂ (R.compactCartanLowestVermaAction Δ X₀ lam) (z : U) =
      R.compactCartanCentralCharacter h𝔱 hΔ lam z • 1 := by
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  have hΔ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  have he : (Neg.neg : W → W) '' Δ = R.positiveRootsOf 𝔱 (-X₀) := by
    rw [R.positiveRootsOf_neg_eq_neg_image h𝔱, hΔX₀]
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 (-X₀) hneg
  rw [R.compactCartanCentralCharacter_eq_of_positiveSystems h𝔱 hΔ hΔ' lam,
    R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ' he S hw hb lam,
    rho_neg_image, sub_neg_eq_add]
  let ν := R.complexCartanForm (lam + rho Δ)
  let d := R.compactCartanLowestVermaAction Δ X₀ lam
  let m := R.compactCartanLowestVermaUnit Δ X₀ lam
  let T := UniversalEnvelopingAlgebra.lift ℂ d
  let c := S.highestWeightCharacter (R.isLieAbelian_complexCartan h𝔱.1) ν z
  obtain ⟨hk, hwt, hc⟩ := highestWeightVermaLieAction_unit H (-Complex.I • R.complexCartanOne (-X₀)) ν
  have hm : T (z : U) m = c • m := S.lift_apply_eq_highestWeightCharacter_smul
    (R.isLieAbelian_complexCartan h𝔱.1) ν d m hk hwt z
  change cyclicLieSubmodule d m = ⊤ at hc
  apply LinearMap.ext
  intro v
  have hv : v ∈ cyclicLieSubmodule d m := hc.symm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := hv
  change T a m = v at ha
  change T (z : U) v = c • v
  rw [← ha, ← Module.End.mul_apply, ← map_mul, ← Subalgebra.mem_center_iff.mp z.property a,
    map_mul, Module.End.mul_apply, hm, map_smul]

end Langlands.RealReductive.RealReductiveGroup
