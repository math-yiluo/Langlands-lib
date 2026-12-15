import Langlands.Representation.RealReductive.CuspidalStagesSummands
import Langlands.Representation.RealReductive.DiscreteSeriesInductionFineConstituentsStatement
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # Fine presentations from the discrete-series model of the intermediate induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} {d : CuspidalInductionStages P δ ν}

local notation "B" => d.refiningParabolic
local notation "Q" => d.leviParabolic
local notation "σ" => δ.comapEquiv d.leviCoefficientEquiv.symm

/-- The intermediate induction with its coefficient pulled back from the original zero Levi. -/
def CuspidalInductionStages.leviSeries (D : CuspidalInductionStages P δ ν) :
    HilbertRepresentation.{v, max v w} D.refiningParabolic.leviSubgroup :=
  D.leviParabolic.normalizedInduction (δ.comapEquiv D.leviCoefficientEquiv.symm) D.leviExponent

namespace CuspidalInductionSummands

variable (S : CuspidalInductionSummands d) (i : Fin S.count)

/-- Transport the isometric embedding through the coefficient comparison. -/
theorem exists_leviSeries_embedding :
    ∃ e : (S.representation i).Space →ₗᵢ[ℂ] d.leviSeries.Space,
      ∀ g x, e ((S.representation i).action g x) = d.leviSeries.action g (e x) := by
  obtain ⟨a, ha⟩ := d.sameActionOnLevi
  have hb : ∀ m x, a.symm (d.onLevi.action m x) = (σ).action m (a.symm x) := by
    intro m x
    apply a.injective
    rw [a.apply_symm_apply]
    exact ((ha (d.leviCoefficientEquiv.symm m) m rfl (a.symm x)).trans
      (congrArg (d.onLevi.action m) (a.apply_symm_apply x))).symm
  let E := (Q).normalizedInductionCoeffEquiv («σ» := d.onLevi) (τ := σ) d.leviExponent a.symm hb
  exact ⟨E.toLinearIsometry.comp (S.embedding i), fun g x =>
    (congrArg E (S.intertwines i g x)).trans
      ((Q).normalizedInductionCoeffEquiv_intertwines («σ» := d.onLevi) (τ := σ)
        d.leviExponent a.symm hb g (S.embedding i x))⟩

/-- A fine presentation of an imaginary constituent inside the full Levi
refines the outer parabolic and extends the outer exponent. -/
theorem exists_fine_of_constituents
    (hf : DiscreteSeriesInductionFineConstituentsStatement.{u,v,max v w})
    (hR : R.IsConnectedRealPoints) (hδ : IsVoganCuspidalRepresentation P δ) :
    ∃ (P' : ParabolicPair R) (δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup)
      (η : P'.ComplexDual), P'.parabolicSubgroup ≤ (B).parabolicSubgroup ∧
      (B).splitPart ≤ P'.splitPart ∧ P'.IsFineBasicData δ' η ∧
      (∀ H : P'.splitPart, (H : A) ∈ P'.splitPartInZeroLevi (B) → (η H).re = 0) ∧
      (∀ (H : P'.splitPart) (H' : (B).splitPart), (H : A) = (H' : A) →
        η H = d.refiningExponent H') ∧
      (S.induce i).IsEquivalent (P'.normalizedInduction δ' η) := by
  have hc := P.isCuspidal_toUnitsEquiv (Q) d.leviCoefficientEquiv (fun _ => rfl)
    (B).leviGroup_dagger.symm hδ.1
  have hs := d.leviCoefficient_discrete hδ
  have hu : (Q).IsBasicData (σ) d.leviExponent := ⟨hc, Or.inl hs⟩
  obtain ⟨T, ε, μ, _, hε, hμ, e, he⟩ := hf A _ (B).leviGroup (Q) (σ) d.leviExponent
    (S.representation i) S.leviHasConnectedRealPoints hc hs hu.isUnitary d.imaginary
    (S.irreducible i) (S.isUnitary i) (S.exists_leviSeries_embedding i)
  exact (B).exists_fineBasicRefinement d.refiningExponent T ε μ hR (S.representation i)
    hε hμ e he

end CuspidalInductionSummands

end Langlands.RealReductive
