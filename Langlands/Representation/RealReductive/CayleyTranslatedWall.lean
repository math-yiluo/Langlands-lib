import Langlands.Representation.RealReductive.CayleyWallTranslation
import Langlands.Representation.RealReductive.TranslationAdjacentSum
import Langlands.Representation.RealReductive.CayleyFullLeviDecomposition
import Langlands.Representation.RealReductive.NormalizedInductionOfAdmissible

/-! # The two-limit formula from translation along an inverse Cayley wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} [ConnectedSpace G]

namespace RealReductiveGroup
section Translation
variable {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {β lam : t →ₗ[ℝ] ℂ} {π₁ π₂ F : HilbertRepresentation.{v,w} G}
  {π : HilbertRepresentation.{v,i} G} {δ : HilbertRepresentation.{v,j} G}

/-- A common factor at the negative of the wall shift gives two fine limits
in every unitary realization of the translated sum. -/
theorem IsAdjacentLimitSum.exists_fine_simpleWallShift
    (h : IsAdjacentLimitSum π π₁ π₂) (ha : IsAdmissibleLC π.action R.maximalCompact)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0) (hr : R.IsRegularOnCompactRoots lam)
    (h₁ : R.IsLimitOfDiscreteSeries t (lam + simpleWallShift Δ β) Δ π₁)
    (h₂ : R.IsLimitOfDiscreteSeries t (lam + simpleWallShift Δ β) (reversePositiveRoot Δ β) π₂)
    (hF : R.IsHilbertBottomFactor Δ (-(simpleWallShift Δ β)) F)
    (hδ : δ.IsUnitaryTranslation π (hilbertGKModule R F) (R.compactCartanCentralCharacter ht hΔ lam)
      R.isInnerType_of_connectedSpace) :
    ∃ δ₁ δ₂ : HilbertRepresentation.{v,w} G, IsAdjacentLimitSum δ δ₁ δ₂ ∧
      R.IsLimitOfDiscreteSeries t lam Δ δ₁ ∧ R.IsLimitOfDiscreteSeries t lam (reversePositiveRoot Δ β) δ₂ ∧
      (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  have hdμ := isDominant_simpleWallShift ht hΔ hs R.isInnerType_of_connectedSpace
  have hiμ := isAnalyticallyIntegral_simpleWallShift ht hΔ hs
  have hΔ' := h₂.2.2.1
  have hF' := hF.reversePositiveRoot_of_zero ht hΔ hs.1 hΔ'
    (by rw [LinearMap.neg_apply, simpleWallShift_apply_corootVector ht hΔ hs, neg_zero])
  obtain ⟨δ₁, hδ₁⟩ := exists_unitaryTranslatedLimit ht hΔ h₁ hd (hr.nondegenerate _) hdμ hiμ hF
  obtain ⟨δ₂, hδ₂⟩ := exists_unitaryTranslatedLimit ht hΔ' h₂
    (hd.reversePositiveRoot_of_zero ht hz) (hr.nondegenerate _)
    (hdμ.reversePositiveRoot_of_zero ht (rootPairing_simpleWallShift_self ht hΔ hs)) hiμ hF'
  let : FiniteDimensional ℂ F.Space := hF.1
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  refine ⟨δ₁, δ₂, ?_, hδ₁.2.2.1, hδ₂.2.2.1,
    ⟨hr.isFineLimit hδ₁.2.2.1 hδ₁.2.1, hδ₁.1⟩, ⟨hr.isFineLimit hδ₂.2.2.1 hδ₂.2.1, hδ₂.1⟩⟩
  exact h.translation ha (R.isAdmissibleLC_of_isLimitOfDiscreteSeries h₁)
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries h₂) hδ
    ⟨hδ₁.1, R.isAdmissibleLC_of_isLimitOfDiscreteSeries hδ₁.2.2.1, hδ₁.2.2.2.symm⟩ hδ₁.2.1
    ⟨hδ₂.1, R.isAdmissibleLC_of_isLimitOfDiscreteSeries hδ₂.2.2.1, (hδ₂.equivalent_at hΔ).symm⟩ hδ₂.2.1
end Translation

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable [MeasurableSpace G] [BorelSpace G] {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
  {Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
local notation "t" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "μ" => simpleWallShift Δ β

include hα in
set_option maxHeartbeats 1800000 in
/-- At the shifted parameter the strict roots select exactly the desired
two chambers. Apply the one-pair induction formula there and translate back. -/
theorem exists_fine_limits_of_translatedWallSeries
    [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
    {m : Measure Q.zeroLevi.zeroGroup} [m.IsHaarMeasure]
    {σ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
    {F : HilbertRepresentation.{v,w} G} {δ : HilbertRepresentation.{v,j} G}
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hw : C.IsWallLeviSeries hh ht Q hQ m (strictParameterRoots ht (lam + μ)) β (lam + μ) σ)
    (hσ : Q.zeroLevi.IsIrreducibleDiscreteSeries σ) (hF : R.IsHilbertBottomFactor Δ (-μ) F)
    (hδ : δ.IsUnitaryTranslation (Q.normalizedInduction σ 0) (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace) :
    ∃ δ₁ δ₂ : HilbertRepresentation.{v,w} G, IsAdjacentLimitSum δ δ₁ δ₂ ∧
      R.IsLimitOfDiscreteSeries t lam Δ δ₁ ∧ R.IsLimitOfDiscreteSeries t lam (reversePositiveRoot Δ β) δ₂ ∧
      (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  have hc := Q.isCuspidal_of_hasCompactCartan
    ⟨_, Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ⟩
  obtain ⟨hl, hz', hp, he⟩ := simpleWallShift_onePair ht hΔ hs R.isInnerType_of_connectedSpace hd hz hi
  obtain ⟨τ, hsum, hτ⟩ := C.exists_orthogonal_limits_of_wallLeviSeries.{u,v,w,i}
    hh hα ht Q hQ hR hl hz' hp hw ⟨hc, .inl hσ⟩ hσ
  have h : IsAdjacentLimitSum (Q.normalizedInduction σ 0) (τ true) (τ false) := by
    unfold IsAdjacentLimitSum
    rwa [show (fun a : Bool => if a then τ true else τ false) = τ by funext a; cases a <;> rfl]
  have hβ : β ∈ R.positiveRootsFinset ht hΔ := (R.mem_positiveRootsFinset ht hΔ).mpr hs.1
  have hset : (R.positiveRootsFinset ht hΔ : Set _) = Δ := by ext; simp
  have h₁ := (hτ true).2.1
  have h₂ := (hτ false).2.1
  simp only [ite_true, he, Finset.insert_erase hβ, hset] at h₁
  simp only [Bool.false_eq_true, ite_false, he, Finset.coe_insert, Finset.coe_erase, hset] at h₂
  exact h.exists_fine_simpleWallShift (Q.normalizedInductionOfAdmissible σ 0 hσ.2.1)
    ht hΔ hs hd hz hr h₁ h₂ hF hδ

end RealCartanRootTriple
end RealReductiveGroup
namespace ParabolicPair
open RealReductiveGroup
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
variable (Q : ParabolicPair R) (π : HilbertRepresentation.{v,i} G)

/-- A comparison of `π` with the full translated block of a shifted
wall induction. The target parameter can be singular at additional roots. -/
def HasWallTranslation : Prop :=
  ∃ (_ : MeasurableSpace G) (_ : BorelSpace G)
    (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ) (C : R.RealCartanRootTriple h α)
    (hh : R.IsThetaStableCartan h) (_ : R.IsRealCartanRoot h α)
    (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ) (Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ))
    (hΔ : R.IsPositiveSystem _ Δ)
    (_ : Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ))
    (m : Measure Q.zeroLevi.zeroGroup) (_ : m.IsHaarMeasure)
    (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (F : HilbertRepresentation.{v,w} G),
    let β := C.inverseCayleyRoot hh.1
    let μ := simpleWallShift Δ β
    IsSimpleRoot Δ β ∧ R.IsDominant _ Δ lam ∧ R.rootPairing _ lam β = 0 ∧
    R.IsAnalyticallyIntegral _ (lam - RealReductiveGroup.rho Δ) ∧ R.IsRegularOnCompactRoots lam ∧
    C.IsWallLeviSeries hh ht Q hQ m (strictParameterRoots ht (lam + μ)) β (lam + μ) σ ∧
    Q.zeroLevi.IsIrreducibleDiscreteSeries σ ∧ R.IsHilbertBottomFactor Δ (-μ) F ∧
    ((hilbertGKModule R (Q.normalizedInduction σ 0)).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace).IsEquivalent
        (hilbertGKModule R π)

set_option maxHeartbeats 1400000 in
/-- For a unitary admissible representation, the comparison produces an
orthogonal sum with two unitary fine limits. -/
theorem HasWallTranslation.exists_fine_limits (hw : Q.HasWallTranslation.{u,v,w,i} π)
    (hR : R.IsConnectedRealPoints) (ha : IsAdmissibleLC π.action R.maximalCompact)
    (hu : π.IsUnitary) : R.HasCompactCartan ∧ ∃ τ : Bool → HilbertRepresentation.{v,w} G,
      π.IsOrthogonalSumOf τ ∧ ∀ a, R.IsFineLimit (τ a) ∧ (τ a).IsUnitary := by
  obtain ⟨mG, bG, h, α, C, hh, hα, ht, hQ, lam, Δ, hΔ, f, m, hm, σ, F,
    hs, hd, hz, hi, hr, hw, hσ, hF, he⟩ := hw
  obtain ⟨δ₁, δ₂, hsum, _, _, h₁, h₂⟩ := C.exists_fine_limits_of_translatedWallSeries
    hh hα ht Q hQ (δ := π) hR hΔ hs hd hz hi hr hw hσ hF ⟨hu, ha, he⟩
  refine ⟨⟨_, ht⟩, fun a => if a then δ₁ else δ₂, hsum, ?_⟩
  rintro (_|_)
  · exact h₂
  · exact h₁

/-- A translated wall comparison for an imaginary induction implies the
Cayley decomposition, including the singular coroot witnesses. -/
theorem hasCayleyDecomposition_of_wallTranslation (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
    (ν : Q.ComplexDual) (hR : R.IsConnectedRealPoints) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    (hw : Q.HasWallTranslation.{u,v,w,max v w} (Q.normalizedInduction σ ν)) :
    Q.HasCayleyDecomposition σ ν := by
  have h := Q.isUnitary_normalizedInduction σ ν R.isInnerType_of_connectedSpace hu hν
  obtain ⟨ht, τ, hs, hf⟩ := HasWallTranslation.exists_fine_limits Q _ hw hR
    (Q.normalizedInductionOfAdmissible σ ν hd.2.1) h
  exact Q.hasCayleyDecomposition_of_fineLimits σ ν hR ht h τ hs hf

end ParabolicPair
end Langlands.RealReductive
