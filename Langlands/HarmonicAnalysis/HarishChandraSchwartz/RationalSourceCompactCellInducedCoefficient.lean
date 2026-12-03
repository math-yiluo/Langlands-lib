import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitPositiveConstantTerm
import Langlands.Representation.Plancherel.DynamicOppositeStandardIntertwining
import Langlands.Representation.Plancherel.NormalizedCompactPicture

/-! # The weak term of an induced coefficient with opposite open-cell support -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.Jacquet
open Langlands.Haar Langlands.Aubert.General Langlands.Induction
open Langlands.HarishChandraSchwartz

namespace Langlands.Plancherel.RationalDynamicSource

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] sourceGlobalPointTopology sourceGlobalPointMeasurable
  sourceGlobalPointBorel sourceGlobalFieldT2 sourceGlobalPointTopologicalGroup
  sourceGlobalPointT2 sourceGlobalPointLocallyCompact sourceGlobalPointNonarchimedean
  sourceGlobalFieldSecondCountable sourceGlobalPointSecondCountable subgroupSecondCountableGlobal
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLeviPoints χ))

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "P" => SubgroupFunctor.carrier (Dynamic.parabolic χ) (Over.mk (𝟙 (Spec (CommRingCat.of F))))
set_option hygiene false in
local notation "Uo" => unipotentPoints (oppositeCocharacter χ)
set_option hygiene false in
local notation "d" => DynamicOppositeStandardIntertwining.decomposition χ
set_option hygiene false in
local notation "hU" => isClosed_unipotentPoints χ
set_option hygiene false in
local notation "I" => normalizedInductionFunctor d hU
set_option hygiene false in
local notation "ev" => eval P (inducingRepresentation d hU A)
set_option hygiene false in
local notation "evDual" => eval P (inducingRepresentation d hU A.contragredient)

/-- The compact integral pairing of a translated induced vector with a
vector induced from the smooth dual. -/
def compactCellInducedCoefficient (v : (I).obj A) (ℓ : (I).obj A.contragredient) (g : Γ) : ℂ :=
  ∫ k in (K : Set Γ), (evDual ℓ k).val (ev v (k * g)) ∂ambientHaar K hK

set_option maxHeartbeats 3200000 in
/-- If the dual vector is supported in the opposite compact cell, its
integral on the opposite radical gives the exact weak constant term. The
unitary central action of the inducing representation makes the computed
constant term entirely weak. -/
theorem weakDynamicConstantTerm_compactCellInducedCoefficient
    (hG : IsConnectedReductive G) (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (hA : A.IsAdmissible) (v : (I).obj A) (ℓ : (I).obj A.contragredient)
    (hsupp : ∀ g : Γ, evDual ℓ g ≠ 0 → ∃ p : P, ∃ u : Uo, (u : Γ) ∈ K ∧ g = (p : Γ) * (u : Γ))
    (ℓ₀ : SmoothDual A.representation)
    (hint : ∀ v₀ : A, (∫ u in {u : Uo | (u : Γ) ∈ K}, (evDual ℓ (u : Γ)).val v₀
      ∂radicalHaar (oppositeCocharacter χ) K hK) = ℓ₀.val v₀)
    (ξ : Multiplicative ℤ →* ℂˣ) (hunit : ∀ n, ‖(ξ n : ℂ)‖ = 1)
    (hξ : ∀ n (v₀ : A), A.representation
      (zpowersHom _ (dynamicCocharPoint χ t) n) v₀ = (ξ n : ℂ) • v₀) :
    weakPart (zpowersHom _ (dynamicCocharPoint χ t))
        (dynamicConstantTerm χ t (compactCellInducedCoefficient χ K hK A v ℓ)) =
      fun m => (gammaReal χ K hK : ℂ)⁻¹ * ℓ₀.val (A.representation m (ev v 1)) := by
  have := hG.smooth
  let E := compactCellCoefficientConstantTerm χ K hK A.representation (ev v 1)
    (fun g => (evDual ℓ g).val)
  have hP : IsClosed (P : Set Γ) := isClosed_dynamic_parabolic F G χ
  have hct : IsDynamicConstantTerm χ t (compactCellInducedCoefficient χ K hK A v ℓ) E := by
    apply isDynamicConstantTerm_compactCellCoefficient χ K hK A.representation hG t ht
    · intro p hp g g'
      erw [eval_covariant P (inducingRepresentation d hU A.contragredient) ℓ p g,
        eval_covariant P (inducingRepresentation d hU A) v p g']
      have hδ := HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen
        (unipotentPoints χ) P hU (d).le_normalizer hP K hK hp
      change smoothDualPairing A.representation
        ((HaarModulus.closedHalfCharacter (unipotentPoints χ) hU P (d).le_normalizer p : ℂ) •
          A.contragredient.representation ((d).projection p) (evDual ℓ g))
        ((HaarModulus.closedHalfCharacter (unipotentPoints χ) hU P (d).le_normalizer p : ℂ) •
          A.representation ((d).projection p) (ev v g')) = _
      rw [hδ, Units.val_one, one_smul, one_smul]
      exact smoothDualPairing_invariant (ρ := A.representation) _ _ _
    · intro m g
      let p : P := ⟨m, (d).levi_le m.property⟩
      change ev v ((p : Γ) * g) = _
      erw [eval_covariant P (inducingRepresentation d hU A) v p g]
      change (HaarModulus.closedHalfCharacter (unipotentPoints χ) hU P (d).le_normalizer p : ℂ) •
        A.representation ((d).projection p) (ev v g) = _
      rw [(d).projection_levi m, closedHalfCharacter_levi d hU m]
      rfl
    · obtain ⟨J, hJ⟩ := ((I).obj A).isSmooth v
      exact ⟨J, fun g j hj => eval_mul_of_mem_fixedVectors _ _ _ hJ ⟨j, hj⟩ g⟩
    · intro x
      exact ((eval_isLocallyConstant _ _ ℓ).comp₂
        ((eval_isLocallyConstant _ _ v).comp_continuous (continuous_id.mul continuous_const))
        (fun ℓk y => ℓk.val y)).continuous.stronglyMeasurable
    · exact fun g hg => hsupp g (fun h => hg (by rw [h]; rfl))
  let ℓγ : SmoothDual A.representation := (gammaReal χ K hK : ℂ)⁻¹ • ℓ₀
  have hE : E = matrixCoefficient A.representation ℓγ.val (ev v 1) := by
    funext m
    change (gammaReal χ K hK : ℂ)⁻¹ * (∫ u in {u : Uo | (u : Γ) ∈ K},
      (evDual ℓ (u : Γ)).val (A.representation m (ev v 1))
        ∂radicalHaar (oppositeCocharacter χ) K hK) = _
    rw [hint]
    rfl
  have hR : IsRightFinite (dynamicCocharSubgroup χ t) E :=
    isRightFinite_of_mem_coefficientFunctionSpace hA _ (dynamicCocharSubgroup_central χ t)
      (hE.symm ▸ matrixCoefficient_mem_coefficientFunctionSpace A ℓγ (ev v 1))
  rw [dynamicConstantTerm_eq χ t hR hct]
  have hweak : E ∈ weakExponentSpace (zpowersHom _ (dynamicCocharPoint χ t)) := by
    rw [hE]
    refine Submodule.mem_iSup_of_mem (fun n => (ξ n : ℂ)) (Submodule.mem_iSup_of_mem hunit ?_)
    apply coefficient_mem_jointGenEigenspace _ A.representation ℓγ.val
    refine mem_jointGenEigenspace.mpr fun n => ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      MonoidHom.comp_apply, hξ, sub_self]
  calc
    weakPart (zpowersHom _ (dynamicCocharPoint χ t)) E = E :=
      weakPart_eq_of_mem _ hweak (by rw [sub_self]; exact Submodule.zero_mem _)
    _ = _ := by rw [hE]; rfl

end Langlands.Plancherel.RationalDynamicSource
