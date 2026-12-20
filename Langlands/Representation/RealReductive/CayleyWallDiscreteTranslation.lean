import Langlands.Representation.RealReductive.RegularLimitEquivalence

/-! # Translation of a discrete wall coefficient and its induced sum -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The positive roots retained when passing through the chosen simple wall. -/
def wallChamberRoots {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (β : t →ₗ[ℝ] ℂ) : Finset (t →ₗ[ℝ] ℂ) :=
  (R.positiveRootsFinset ht hΔ).erase β

theorem insert_wallChamberRoots {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {β : t →ₗ[ℝ] ℂ} (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β) :
    ((insert β (wallChamberRoots ht hΔ β) : Finset _) : Set _) = Δ := by
  have hb := (R.mem_positiveRootsFinset ht hΔ).mpr hs.1
  rw [wallChamberRoots, Finset.insert_erase hb]
  ext
  simp

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
attribute [local irreducible] ParabolicPair.normalizedInduction wallCoefficientBlock connectedWallCoefficientBlock
variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {m : Measure Q.zeroLevi.zeroGroup} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
  {Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "μ" => simpleWallShift Δ β
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
set_option maxHeartbeats 2200000
include hα ht

/-- There is always a discrete wall series after the simple shift. -/
theorem exists_shiftedWallLeviSeries [Fintype (M ⧸ U)] (m : Measure Q.zeroLevi.zeroGroup)
    [m.IsHaarMeasure] (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) :
    ∃ σ : HilbertRepresentation.{v,w} M,
      C.IsWallLeviSeries hh ht Q hQ m (strictParameterRoots ht (lam + μ)) β (lam + μ) σ ∧
      Q.zeroLevi.IsIrreducibleDiscreteSeries σ := by
  obtain ⟨hl,hz',hp,_⟩ := simpleWallShift_onePair ht hΔ hs R.isInnerType_of_connectedSpace hd hz hi
  have hb : R.IsRoot T β := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  obtain ⟨hn,hn',_,_,_,_,h₁,h₂⟩ := hp.exists_adjacent_limits.{u,v,w} ht hl hb
    (C.not_isCompactRoot_inverseCayleyRoot hh) hz'
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  obtain ⟨σ,hw,_,hσ⟩ := C.exists_wallLeviSeries.{u,v,w} hh hα ht Q hQ h₁.2.2.1 hg m
    hn hn' h₂.2.2.1 hl h₁.2.2.2.1 (hp.regular_on_kernel ht hb hg)
  exact ⟨σ,hw,hσ⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- The lower discrete series determines the entire connected block since
its parameter is regular on the connected zero Levi. -/
theorem connectedWallCoefficientBlock_equivalent (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) {F : HilbertRepresentation.{v,max u v w} G}
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) (hM : Q.zeroLevi.IsInnerType)
    {n : Measure (D).zeroGroup} {σ τ : HilbertRepresentation.{v,max u v w} H}
    (hσ : (D).IsDiscreteSeriesOfParameter t₁ (L (lam + μ)) n σ)
    (hτ : (D).IsDiscreteSeriesOfParameter t₁ (L lam) n τ) :
    (C.connectedWallCoefficientBlock hh Q hQ lam F σ hM).IsEquivalent (hilbertGKModule (D) τ) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let S := wallChamberRoots ht hΔ β
  let Δ' := ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
  have he : Δ' = Δ := insert_wallChamberRoots ht hΔ hs
  have hΔ' : R.IsPositiveSystem T Δ' := he.symm ▸ hΔ
  have hs' : IsSimpleRoot Δ' β := he.symm ▸ hs
  have hd' : R.IsDominant T Δ' lam := he.symm ▸ hd
  have hi' : R.IsAnalyticallyIntegral T (lam - rho Δ') := he.symm ▸ hi
  have hF' : R.IsHilbertBottomFactor Δ' (-(simpleWallShift Δ' β)) F := he.symm ▸ hF
  have hσ' : (D).IsDiscreteSeriesOfParameter t₁ (L (lam + simpleWallShift Δ' β)) n σ := he.symm ▸ hσ
  obtain ⟨δ,hδ,heq⟩ := C.exists_limit_connectedWallCoefficientBlock hh hα ht Q hQ
    (S := S) hΔ' hs' hd' hz hi' hF' hM hσ'
  exact heq.trans (hδ.equivalent_discreteSeries hτ)

/-- The compact scalar and the connected block comparison identify the full
translated wall coefficient with the prescribed lower discrete series. -/
theorem isWallCoefficientTranslation_of_wallLeviSeries [Fintype (M ⧸ U)]
    (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) {F : HilbertRepresentation.{v,max u v w} G}
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) (hM : Q.zeroLevi.IsInnerType)
    {σ τ : HilbertRepresentation.{v,max u v w} M}
    (hw : C.IsWallLeviSeries hh ht Q hQ m (strictParameterRoots ht (lam + μ)) β (lam + μ) σ)
    (hw' : C.IsWallLeviSeries hh ht Q hQ m (wallChamberRoots ht hΔ β) β lam τ)
    (hσ : Q.zeroLevi.IsIrreducibleDiscreteSeries σ) (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ) :
    C.IsWallCoefficientTranslation hh Q hQ lam μ F σ τ hM := by
  let : FiniteDimensional ℂ F.Space := hF.1
  have he : strictParameterRoots ht (lam + μ) = wallChamberRoots ht hΔ β :=
    (simpleWallShift_onePair ht hΔ hs R.isInnerType_of_connectedSpace hd hz hi).2.2.2
  rw [he] at hw
  exact C.isWallCoefficientTranslation_simpleWallShift hh ht Q hQ (lam := lam) hΔ hs F hM hw hw' hσ hτ
    (fun _ _ hu hl => C.connectedWallCoefficientBlock_equivalent hh hα ht Q hQ hΔ hs hd hz hi hF hM hu hl)

/-- The lower wall prescription gives the two adjacent limits in the specified chambers. -/
theorem exists_fine_limits_of_chamberWallLeviSeries [Fintype (M ⧸ U)] [m.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    {τ : HilbertRepresentation.{v,max u v w} M}
    (hw : C.IsWallLeviSeries hh ht Q hQ m (wallChamberRoots ht hΔ β) β lam τ)
    (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ) :
    ∃ δ₁ δ₂ : HilbertRepresentation.{v,max u v w} G, IsAdjacentLimitSum (Q.normalizedInduction τ 0) δ₁ δ₂ ∧
      R.IsLimitOfDiscreteSeries T lam Δ δ₁ ∧ R.IsLimitOfDiscreteSeries T lam (reversePositiveRoot Δ β) δ₂ ∧
      (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  have hI := R.isInnerType_of_connectedSpace
  have hM := Q.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R Q hI).2.2.1
  obtain ⟨σ,hw',hσ⟩ := C.exists_shiftedWallLeviSeries.{u,v,max u v w} hh hα ht Q hQ m hΔ hs hd hz hi
  obtain ⟨F,hF⟩ := exists_hilbertBottomFactor.{u,v,max u v w} ht hΔ
    (isDominant_simpleWallShift ht hΔ hs hI) (isAnalyticallyIntegral_simpleWallShift ht hΔ hs)
  have htr := C.isWallCoefficientTranslation_of_wallLeviSeries hh hα ht Q hQ hΔ hs hd hz hi hF hM
    hw' hw hσ hτ
  have hc := Q.isCuspidal_of_hasCompactCartan
    ⟨_,Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ⟩
  have hu : Q.IsBasicData τ 0 := ⟨hc,.inl hτ⟩
  exact C.exists_fine_limits_of_translatedWallSeries hh hα ht Q hQ hR hΔ hs hd hz hi hr hw' hσ hF
    ⟨Q.isUnitary_normalizedInduction τ 0 hI hu.isUnitary (fun _ => rfl),
     Q.normalizedInductionOfAdmissible τ 0 hτ.2.1,
     C.translation_normalizedInduction_wall hh ht Q hQ hΔ hs hd hz hi hF hσ.2.1 hτ.2.1 htr⟩

/-- Induction of the discrete series with the prescribed wall data at zero
split parameter has the transformed Hilbert decomposition. -/
theorem hasCayleyDecomposition_of_chamberWallLeviSeries [Fintype (M ⧸ U)] [m.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    {τ : HilbertRepresentation.{v,max u v w} M}
    (hw : C.IsWallLeviSeries hh ht Q hQ m (wallChamberRoots ht hΔ β) β lam τ)
    (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ) :
    Q.HasCayleyDecomposition τ 0 := by
  obtain ⟨δ₁,δ₂,hsum,_,_,h₁,h₂⟩ := C.exists_fine_limits_of_chamberWallLeviSeries
    hh hα ht Q hQ hR hΔ hs hd hz hi hr hw hτ
  have hc := Q.isCuspidal_of_hasCompactCartan
    ⟨_,Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ⟩
  have hb : Q.IsBasicData τ 0 := ⟨hc,.inl hτ⟩
  have hu := Q.isUnitary_normalizedInduction τ 0 R.isInnerType_of_connectedSpace
    hb.isUnitary (fun _ => rfl)
  refine Q.hasCayleyDecomposition_of_fineLimits τ 0 hR ⟨_,ht⟩ hu
    (fun a : Bool => if a then δ₁ else δ₂) hsum ?_
  rintro (_|_)
  · exact h₂
  · exact h₁

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
