import Langlands.Shimura.Unitary.HarrisClozelRegularElementaryTrace
import Langlands.Shimura.Unitary.HarrisClozelRegularCompletion
import Langlands.BaseChange.CyclicExternalTensorTrace
import Langlands.Representation.Jacquet.SphericalBorelJacquet

/-! # Regular split tests for a spherical representation -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.HarrisClozel

open Correspondence Langlands.CentralSimple
open scoped TensorProduct
open Langlands.BaseChange Langlands.HarmonicAnalysis MeasureTheory Langlands.Unramified Conductor
open GeneralLinear.BlockShape ClassFieldTheory.Local

universe v

/-- The intrinsic test for regularity in a split algebra reduces to the ordinary one. -/
theorem isRegularCompletionUnit_matrix (K : Type) [Field K] {r : ℕ}
    (x : GeneralLinear (r + 1) K) :
    IsRegularCompletionUnit K (Matrix (Fin (r + 1)) (Fin (r + 1)) K) x ↔
      x.val.charpoly.Separable := by
  let A : CSA K := { toAlgCat := AlgCat.of K (Matrix (Fin (r + 1)) (Fin (r + 1)) K) }
  let t : K ⊗[K] A ≃ₐ[K] Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Algebra.TensorProduct.lid K A
  have h := reducedCharpoly_map_chart_fintype A t x.val
  change (reducedCharpoly K A x.val).Separable ↔ _
  rw [Algebra.algebraMap_self, Polynomial.map_id] at h
  rw [h]
  simp only [t, Algebra.TensorProduct.lid_tmul, one_smul]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (r + 1) E.Carrier) V)

/-- Sphericality supplies the nonzero integral Jacquet fixed space for regular tests. -/
theorem nontrivial_borelJacquetFixed_of_spherical (hρ : IsSmooth ρ)
    (hs : fixedVectors ρ (sphericalSubgroup E r) ≠ ⊥) :
    Nontrivial (borelJacquetFixed E ρ) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hK : (principalLevelOpenSubgroup E.Carrier r 0).toSubgroup = sphericalSubgroup E r :=
    principalLevelSubgroup_zero E.Carrier r
  obtain ⟨y, hy⟩ := Jacquet.sphericalBorelJacquet_fixed_nonzero ρ hρ
    ⟨x, hx0, by rw [hK]; exact hx⟩
  let B := singletons (r + 1)
  have hle : (regularElementaryCompactOpenSubgroup E r).toSubgroup ≤
      (principalLevelOpenSubgroup E.Carrier r 0).toSubgroup := by
    rw [hK]
    exact regularElementaryCompactOpenSubgroup_le_spherical E
  have hm : y.val ∈ (borelJacquetFixed E ρ).map
      (B.jacquetModuleEquiv ρ : B.JacquetModule ρ →ₗ[ℂ] _) := by
    rw [map_borelJacquetFixed]
    exact fixedVectors_antitone _ (Subgroup.comap_mono hle) y.property
  obtain ⟨w, hw, he⟩ := hm
  refine ⟨⟨⟨w, hw⟩, 0, fun h => hy (Subtype.ext ?_)⟩⟩
  rw [← he, show w = 0 from congrArg Subtype.val h, map_zero]
  rfl

local notation "H" => GeneralLinear (r + 1) E.Carrier
local notation "Mat" => Matrix (Fin (r + 1)) (Fin (r + 1)) E.Carrier
local notation "μ" => sphericalHaar E r

variable (hρ : IsAdmissible ρ)

/-- Split tests with regularity expressed in the central simple completion chart. -/
structure SplitMatrixTests where
  factors : Fin 2 → SchwartzBruhat H
  productRegularSupport : ∀ x y, factors 0 x * factors 1 y ≠ 0 →
    IsRegularCompletionUnit E.Carrier Mat (x * y)
  regularSupport : ∀ g, convolutionProduct μ factors g ≠ 0 → IsRegularCompletionUnit E.Carrier Mat g
  character_ne_zero : Character.distribution μ ρ hρ (convolutionProduct μ factors) ≠ 0

theorem splitMatrixTests_nonempty (hirr : ρ.IsIrreducible)
    (hs : fixedVectors ρ (sphericalSubgroup E r) ≠ ⊥) :
    Nonempty (SplitMatrixTests E ρ hρ) := by
  let _ := nontrivial_borelJacquetFixed_of_spherical E ρ hρ.1 hs
  obtain ⟨ψ, hp, hc, hn⟩ := exists_regular_split_pair E ρ hρ hirr
  exact ⟨⟨ψ, fun x y h => (isRegularCompletionUnit_matrix _ _).mpr (hp x y h),
    fun g h => (isRegularCompletionUnit_matrix _ _).mpr (hc g h), hn⟩⟩

/-- The exchange intertwiner on the two copies of the matrix representation
has nonzero twisted trace against the constructed tensor test. -/
theorem SplitMatrixTests.twistedDistribution_ne_zero
    (test : SplitMatrixTests E ρ hρ) :
    let π := FiniteTensor.external (fun _ : Fin 2 => ρ)
    let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin 2 => ρ) (fun _ => hρ)
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm
    twistedDistribution (Measure.pi fun _ : Fin 2 => μ) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) ≠ 0 := by
  intro π hπ S
  have h : twistedDistribution (Measure.pi fun _ : Fin 2 => μ) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor test.factors) =
      Character.distribution μ ρ hρ (convolutionProduct μ test.factors) :=
    cyclicExternalTensorTrace H μ V ρ hρ 1 test.factors
  rw [h]
  exact test.character_ne_zero

end Langlands.Shimura.HarrisClozel
