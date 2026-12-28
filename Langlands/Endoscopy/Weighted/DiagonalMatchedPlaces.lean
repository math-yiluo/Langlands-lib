import Langlands.Endoscopy.Weighted.DiagonalTraceMatches
import Langlands.Endoscopy.Weighted.DiagonalDiscriminantDegree
import Langlands.Endoscopy.Weighted.TransverseMomentProof

/-! # Reduction at large stages to finite comparisons for a diagonal lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates Langlands.Henniart.Laumon
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
universe u v a b c w

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace DiagonalModel

/-- Matching with exponent parameter `⌊m / 2⌋` times the projection degree for
sections with bounded order at the retained place. Use the chosen function fields. -/
def MatchedPlaces {r : ℕ} [NeZero r] (B : E.DiagonalModel π r) (L : E.LocalData A π e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
    (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (N m : ℕ) : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  ∀ {Z : ToralPoint D (SeparableClosure F)} {J : B.Jet Z N}
    (R : TameResultant B.k D.datum E.endoscopicDatum) {x} (hx : J.Sections m x)
    (ht : Transverse.{u,v,u} B R x), B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) →
    ∀ (T : B.BranchList p hx) (b : RegularParameter π ρ S) (hb : B.Represents x b), b.Integral →
      ∀ U : B.FiniteLift (B.twist.P.functionFields true).F (B.twist.P.functionFields true).E x,
        U.TraceMatches L hw hg hc he H R T ht h hi hb (m / 2 * B.twist.P.projectionDegree)

theorem MatchedPlaces.tracePlaces {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
    {hc : E.HasChamber} {he : InvariantFrame σ e} {H : AuxiliaryInputs.{u,v,a,b,c,w} p}
    {h : L.U.Normalized} {hi : ∀ i, (L.Ui i).Normalized} {N m : ℕ}
    (tr : B.MatchedPlaces L hw hg hc he H h hi N m) : B.TracePlaces L hw hg hc he H h hi N m := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro Z J R x hx ht hbound T b hb hbi
  have : CharP B.k p := (algebraMap B.k F).charP (algebraMap B.k F).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : B.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff B.k p]
  obtain ⟨U⟩ := B.finiteLift_nonempty (B.twist.P.functionFields true) hW J hx
  exact ⟨m / 2 * B.twist.P.projectionDegree,
    U.traceCounts_of_matches L hw hg hc he H R T ht h hi hb _ (tr R hx ht hbound T b hb hbi U)
      (branchPartition T.places.length)⟩

end DiagonalModel

/-- It suffices to match the coefficients at arbitrarily large section degrees,
with a residue field threshold allowed to depend on that degree. -/
theorem LocalData.standard_of_matchedPlaces (L : E.LocalData A π e)
    (aux : ∀ {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [CharP K p] {Δ : Type u} [Group Δ] [Finite Δ]
      (δ : UnramifiedQuotient K Δ), LocalFaceModelStatement.{u,u,a,b,c} δ p ∧
        SimpleBaseTransferStatement.{u,u,v,a,b,c,w} δ p)
    (face : ∀ (Q : UnramifiedStage F) [CharP Q.K p] (π' : UnramifiedQuotient Q.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p)
    (large : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e),
      ∀ r : ℕ, ∀ [NeZero r], 1 < r → (¬ p ∣ r) → Nat.card Γ ∣ r →
      ∀ N m₀ : ℕ, ∃ m ≥ m₀, ∃ q : ℕ, ∀ (Q : UnramifiedStage F) [CharP Q.K p],
        q < residueCardinality Q.K → InfinityCartan D (ResidueField Q.K) →
        ∀ {π' : UnramifiedQuotient Q.K Γ} (T : E.LocalData A π' e)
          (h : T.U.Normalized) (hi : ∀ i, (T.Ui i).Normalized)
          (B : E.DiagonalModel π' r), Module.finrank B.k B.K = DiagonalTwist.splittingDegree r →
        ∀ H, B.MatchedPlaces T hw hg hc he H h hi N m) :
    StandardLocalIdentity L p := by
  have H : DiagonalModel.AuxiliaryInputs.{u,v,a,b,c,w} p := by
    intro K _ _ _ _ _ Δ _ _ δ
    exact ⟨(aux δ).1, (aux δ).2, transverseMoment δ p⟩
  apply L.standard_of_placeComparison H face
  intro hw hg hc he r _ hr hp hd N m₀
  obtain ⟨m, hm, q, hq⟩ := large hw hg hc he r hr hp hd N m₀
  refine ⟨m, hm, q, ?_⟩
  intro Q _ hsize hinfty π' T h hi B hB
  apply DiagonalModel.placeComparison_of_tracePlaces
  apply DiagonalModel.MatchedPlaces.tracePlaces
  exact hq Q hsize hinfty T h hi B hB H

end Langlands.Endoscopy.Weighted.RootInduction
