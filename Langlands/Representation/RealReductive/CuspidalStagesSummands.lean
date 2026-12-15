import Langlands.Representation.RealReductive.CuspidalStagesEquivalence
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

/-! # Tempered summands of the intermediate induction in cuspidal stages -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.CuspidalInductionStages

open MeasureTheory ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} (d : CuspidalInductionStages P δ ν)

local notation "B" => d.refiningParabolic
local notation "Q" => d.leviParabolic
local notation "L" => leviGroup (B)
local notation "I" => normalizedInduction (Q) d.onLevi d.leviExponent

/-- The canonical identification of the original and intermediate zero Levis. -/
def leviCoefficientEquiv : P.zeroLeviSubgroup ≃ₜ* (Q).zeroLeviSubgroup :=
  ((B).fullLeviPairZeroEquiv (Q) P d.leviSplitPart.symm).symm

/-- The transplanted coefficient remains an irreducible discrete series. -/
theorem leviCoefficient_discrete (hδ : IsVoganCuspidalRepresentation P δ) :
    (Q).zeroLevi.IsIrreducibleDiscreteSeries (δ.comapEquiv d.leviCoefficientEquiv.symm) := by
  have hd : P.zeroLevi.dagger = (Q).zeroLevi.dagger := by
    rw [zeroLevi_dagger, zeroLevi_dagger, leviGroup_dagger]
  apply P.zeroLevi.isIrreducibleDiscreteSeries_toUnitsEquiv (Q).zeroLevi d.leviCoefficientEquiv
    (fun _ => rfl) hd
  exact ⟨hδ.2.1, hδ.2.2.1, borel _, ⟨rfl⟩, hδ.2.2.2⟩

private theorem exists_split_exp (D : ParabolicPair R) (H : D.splitPart) :
    ∃ Y : D.leviGroup.lieSplitComponent, D.splitPartExp H = D.leviGroup.exp Y.val := by
  let X : D.leviGroup.lieAlgebra := ⟨H, D.mem_leviGroup_lieAlgebra.mpr (D.splitPart_le_leviLie H.2)⟩
  refine ⟨⟨X, D.mem_leviGroup_lieSplitComponent.mpr H.2⟩, ?_⟩
  apply D.leviGroup.toUnits_injective
  rw [D.leviGroup.toUnits_exp, leviGroup_toUnits_apply, coe_splitPartExp, R.toUnits_exp]

private theorem trivial_central_action (D : ParabolicPair R) (hR : R.IsInnerType)
    (σ : HilbertRepresentation.{v,w} D.zeroLeviSubgroup) (η : D.ComplexDual)
    (Y : R.lieSplitComponent) (hY : η (D.centralSplitInclusion Y) = 0)
    (x : D.normalizedInductionSpace σ η) :
    D.normalizedInductionRep σ η (R.exp Y.val) x = x := by
  have h := D.normalizedInductionRep_exp_lieSplitComponent σ η hR Y x
  rw [hY, Complex.exp_zero, one_smul] at h
  exact h

/-- The outer split factor acts trivially even before taking summands. -/
theorem innerInduction_split (hL : (L).IsInnerType) (H : (B).splitPart) (x : (I).Space) :
    (I).action ((B).splitPartExp H) x = x := by
  obtain ⟨Y, he⟩ := exists_split_exp (B) H
  rw [he]
  refine trivial_central_action (Q) hL d.onLevi d.leviExponent Y (d.leviExponentOnSplit _ ?_) x
  rw [coe_centralSplitInclusion]
  exact (B).mem_leviGroup_lieSplitComponent.mp Y.prop

/-- Decompose at the imaginary exponent and identify the coefficient action
using the isometry supplied by the stages. -/
theorem nonempty_summands (hR : R.IsConnectedRealPoints) (hδ : IsVoganCuspidalRepresentation P δ) :
    Nonempty (CuspidalInductionSummands d) := by
  have hL := langlandsDecomposition A G R (B) (connectedRealPointsInnerType A G R hR)
  have hc := hL.2.2.2 hR
  let σ := δ.comapEquiv d.leviCoefficientEquiv.symm
  obtain ⟨hi, _, m, hb, μ, hμ, hds⟩ := d.leviCoefficient_discrete hδ
  let : MeasurableSpace (L).zeroGroup := borel _
  let : BorelSpace (L).zeroGroup := ⟨rfl⟩
  let := (L).locallyCompactSpace_zeroGroup
  let := (L).t2Space
  let μL : Measure (L).zeroGroup := Measure.haar
  obtain ⟨n, π, j, _, _, hj, ho, hs, _, _, ht⟩ := temperedInductionDecomposition A _ (L) (Q) μ μL
    σ d.leviExponent hc hi (isTempered_of_isDiscreteSeries hds) d.imaginary
  obtain ⟨a, ha⟩ := d.sameActionOnLevi
  have ha' : ∀ g x, a (σ.action g x) = d.onLevi.action g (a x) :=
    fun g x => ha (d.leviCoefficientEquiv.symm g) g rfl x
  let E : ((Q).normalizedInduction σ d.leviExponent).Space ≃ₗᵢ[ℂ] (I).Space :=
    (Q).normalizedInductionCoeffEquiv d.leviExponent (σ := σ) (τ := d.onLevi) a ha'
  let e (i : Fin n) : (π i).Space →ₗᵢ[ℂ] (I).Space := E.toLinearIsometry.comp (j i)
  have he (i : Fin n) (g : (B).leviSubgroup) (x : (π i).Space) :
      e i ((π i).action g x) = (I).action g (e i x) :=
    (congrArg E (hj i g x)).trans ((Q).normalizedInductionCoeffEquiv_intertwines
      d.leviExponent (σ := σ) (τ := d.onLevi) a ha' g (j i x))
  refine ⟨⟨n, π, e, he, fun i k h x y => ?_, top_unique ?_, fun i => (ht i).1,
    fun i => ⟨μL, inferInstance, (ht i).2.1⟩, fun i H x => ?_, hc⟩⟩
  · exact (E.inner_map_map (j i x) (j k y)).trans (ho i k h x y)
  · intro y _
    obtain ⟨x, hx⟩ := exists_eq_sum_of_iSup_range_eq_top (π := (Q).normalizedInduction σ d.leviExponent)
      (τ := π) j hs (E.symm y)
    have hy : ∑ i, e i (x i) = y := by
      change ∑ i, E (j i (x i)) = y
      rw [← map_sum]
      exact (congrArg E hx).trans (E.apply_symm_apply y)
    rw [← hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩
  · apply (e i).injective
    rw [he, d.innerInduction_split hL.2.2.1]

end Langlands.RealReductive.CuspidalInductionStages
