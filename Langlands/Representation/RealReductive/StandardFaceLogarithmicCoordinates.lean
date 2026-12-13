import Langlands.Representation.RealReductive.ChamberFaceJointCoordinates
import Langlands.Representation.RealReductive.StandardFaceSimpleCoordinates

/-! # Signed logarithmic coordinates on a standard face -/

noncomputable section

open Set
open scoped Classical

namespace Langlands.RealReductive

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace CoefficientExpansion

variable {P : ParabolicPair R} {ι : Type x} [Fintype ι]

/-- The basis coordinates of a normalized exponent give an affine bijection. -/
def affineLogarithmicWeightEquiv (L : P.splitPart ≃ₗ[ℝ] (ι → ℝ)) : P.ComplexDual ≃ (ι → ℂ) := by
  let b := (Pi.basisFun ℝ ι).map L.symm
  let c : (ι → ℂ) ≃ₗ[ℝ] P.ComplexDual := b.constr ℝ
  let ρ := ParabolicPair.ComplexDual.ofReal P P.rho
  refine ⟨fun ν => c.symm (ν - ρ), fun θ => c θ + ρ, ?_, ?_⟩
  · intro ν
    change c (c.symm (ν - ρ)) + ρ = ν
    rw [LinearEquiv.apply_symm_apply, sub_add_cancel]
  · intro θ
    change c.symm (c θ + ρ - ρ) = θ
    rw [add_sub_cancel_right, LinearEquiv.symm_apply_apply]

@[simp]
theorem affineLogarithmicWeightEquiv_apply (L : P.splitPart ≃ₗ[ℝ] (ι → ℝ)) (ν : P.ComplexDual) :
    affineLogarithmicWeightEquiv L ν = affineLogarithmicWeight L.symm.toLinearMap ν := by
  rfl

end CoefficientExpansion

namespace ParabolicPair.StandardFace

open CoefficientExpansion

variable {P₀ P : ParabolicPair R} (h : P₀.StandardFace P) (hmin : P₀.IsMinimal)
  {I : Type u} [Fintype I] (e : Module.Basis I ℝ P₀.centralSplitRange)

local notation "Δ" => P₀.simpleRestrictedRoots
local notation "S" => h.activeSimpleRoots
local notation "Comp" => (Sᶜ : Set Δ)
local notation "Joint" => I ⊕ S
local notation "L" => P₀.chamberLogarithmicCoordinates hmin e
local notation "D" => P₀.chamberFaceJointDirection S L

/-- Take the central and active coordinates of a point in the minimal split part. -/
def jointLogarithmicProjection (T : P₀.splitPart) : Joint → ℝ :=
  Sum.elim (fun i => L T (Sum.inl i)) (fun j => L T (Sum.inr j.val))

/-- A minimal split point is the sum of its joint direction and complementary offset. -/
theorem jointLogarithmicProjection_add_offset (T : P₀.splitPart) :
    D (h.jointLogarithmicProjection hmin e T) +
      P₀.chamberFaceOffset S L (fun j => L T (Sum.inr j.val)) = T := by
  rw [P₀.chamberFaceJointDirection_add_offset]
  apply (L).injective
  funext i
  cases i with
  | inl i =>
    exact P₀.chamberFaceSplitMap_coord S L _ _ (Sum.inl (Sum.inl i))
  | inr j =>
    by_cases hj : j ∈ S
    · exact P₀.chamberFaceSplitMap_coord S L _ _ (Sum.inr ⟨j, hj⟩)
    · exact P₀.chamberFaceSplitMap_coord S L _ _ (Sum.inl (Sum.inr ⟨j, hj⟩))

theorem jointLogarithmicProjection_jointDirection (x : Joint → ℝ) :
    h.jointLogarithmicProjection hmin e (D x) = x := by
  funext i
  cases i with
  | inl i => exact P₀.chamberFaceJointDirection_coord_central S L x i
  | inr j => exact P₀.chamberFaceJointDirection_coord_active S L x j

private theorem chamberFaceJointDirection_mem (x : Joint → ℝ) : (D x : 𝔸) ∈ P.splitPart := by
  apply (h.mem_splitPart_iff_vanishingSimpleRoots hmin (D x)).mpr
  intro j
  have hz := P₀.chamberFaceJointDirection_coord_compl S L x
    ⟨j.val, h.mem_vanishingSimpleRoots_iff.mp j.property⟩
  simpa only [P₀.chamberLogarithmicCoordinates_inr, neg_eq_zero] using hz

private theorem chamberLogarithmicCoordinates_inclusion_compl (H : P.splitPart) (j : Comp) :
    L (h.inclusion H) (Sum.inr j.val) = 0 := by
  have hz := h.vanishingSimpleRoot_apply_inclusion
    ⟨j.val, h.mem_vanishingSimpleRoots_iff.mpr j.property⟩ H
  rw [P₀.chamberLogarithmicCoordinates_inr, hz, neg_zero]

/-- The split part of the face has the central and signed active simple-root coordinates. -/
def jointLogarithmicCoordinates : P.splitPart ≃ₗ[ℝ] (Joint → ℝ) := by
  let B : (Joint → ℝ) →ₗ[ℝ] P.splitPart :=
    (P₀.splitPart.subtype.comp D).codRestrict _ (h.chamberFaceJointDirection_mem hmin e)
  have hB (x : Joint → ℝ) : h.inclusion (B x) = D x := rfl
  refine (LinearEquiv.ofBijective B ⟨?_, ?_⟩).symm
  · intro x x' hxx'
    have he := congrArg (fun H => h.jointLogarithmicProjection hmin e (h.inclusion H)) hxx'
    simpa only [hB, h.jointLogarithmicProjection_jointDirection hmin e] using he
  · intro H
    refine ⟨h.jointLogarithmicProjection hmin e (h.inclusion H), ?_⟩
    apply Subtype.ext
    have he := h.jointLogarithmicProjection_add_offset hmin e (h.inclusion H)
    have hz : (fun j : Comp => L (h.inclusion H) (Sum.inr j.val)) = 0 :=
      funext (h.chamberLogarithmicCoordinates_inclusion_compl hmin e H)
    rw [hz] at he
    have hzero : P₀.chamberFaceOffset S L 0 = 0 := by
      simp only [ParabolicPair.chamberFaceOffset, show Sum.elim (0 : I → ℝ) (0 : Comp → ℝ) = 0
        from funext (fun i => by cases i <;> rfl), ← Prod.zero_eq_mk, map_zero]
    rw [hzero, add_zero, ← hB] at he
    exact congrArg (fun T : P₀.splitPart => (T : 𝔸)) he

theorem inclusion_jointLogarithmicCoordinates_symm (x : Joint → ℝ) :
    h.inclusion ((h.jointLogarithmicCoordinates hmin e).symm x) = D x := rfl

theorem jointLogarithmicCoordinates_apply (H : P.splitPart) :
    h.jointLogarithmicCoordinates hmin e H = h.jointLogarithmicProjection hmin e (h.inclusion H) := by
  rw [← h.jointLogarithmicProjection_jointDirection hmin e (h.jointLogarithmicCoordinates hmin e H),
    ← h.inclusion_jointLogarithmicCoordinates_symm hmin e, LinearEquiv.symm_apply_apply]

theorem jointLogarithmicCoordinates_inr (H : P.splitPart) (j : S) :
    h.jointLogarithmicCoordinates hmin e H (Sum.inr j) = -h.restrictRoot j.val H := by
  rw [h.jointLogarithmicCoordinates_apply hmin e]
  exact P₀.chamberLogarithmicCoordinates_inr hmin e (h.inclusion H) j.val

/-- Reading the normalized chamber weight along the joint direction is the same
as restricting the exponent and then taking its normalized face weight. -/
theorem affineLogarithmicWeight_chamberFaceJointDirection (ν : P₀.ComplexDual) :
    affineLogarithmicWeight D ν =
      affineLogarithmicWeightEquiv (h.jointLogarithmicCoordinates hmin e) (h.restrictExponent ν) := by
  rw [affineLogarithmicWeightEquiv_apply]
  funext i
  let H := (h.jointLogarithmicCoordinates hmin e).symm (Pi.basisFun ℝ Joint i)
  change ν (D (Pi.basisFun ℝ Joint i)) - (P₀.rho (D (Pi.basisFun ℝ Joint i)) : ℂ) =
    ν (h.inclusion H) - (P.rho H : ℂ)
  rw [← h.inclusion_jointLogarithmicCoordinates_symm hmin e,
    show P₀.rho (h.inclusion H) = P.rho H from DFunLike.congr_fun h.restrictRoot_rho H]

end ParabolicPair.StandardFace

end Langlands.RealReductive
