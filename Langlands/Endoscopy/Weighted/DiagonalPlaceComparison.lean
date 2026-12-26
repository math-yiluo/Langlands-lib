import Langlands.Endoscopy.Weighted.DiagonalRetainedOrder
import Langlands.Endoscopy.Weighted.DiagonalPlaceFactors

/-! # Reduction to the whole comparison on an explicit finite set of places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v a b c w
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace DiagonalModel

/-- Comparison on the full set consisting of the retained place, the split place
and precisely the exceptional places. Only tuples with bounded marked order are tested. -/
def PlaceComparison {r : ℕ} [NeZero r] (B : E.DiagonalModel π r) (L : E.LocalData A π e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
    (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (N m : ℕ) : Prop :=
  ∀ {Z : ToralPoint D (SeparableClosure F)} {J : B.Jet Z N}
    (R : TameResultant B.k D.datum E.endoscopicDatum) {x} (hx : J.Sections m x)
    (ht : Transverse.{u,v,u} B R x), B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) →
    ∀ (T : B.BranchList p hx) (b : RegularParameter π ρ S), B.Represents x b → b.Integral →
      LocalData.LocalFactor.Whole he (T.factors L hw hg hc he H R ht) h hi b
        (branchPartition T.places.length)

end DiagonalModel

local notation "Ω" => SeparableClosure F

/-- To descend to every residue field it suffices to obtain the full comparison
for arbitrarily large degrees, with the retained discriminant bounded before
choosing the degree and the residue threshold. -/
theorem LocalData.standard_of_placeComparison (L : E.LocalData A π e)
    (H : DiagonalModel.AuxiliaryInputs.{u,v,a,b,c,w} p)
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
        B.PlaceComparison T hw hg hc he H h hi N m) :
    StandardLocalIdentity L p := by
  apply L.standard_of_nearby_stages p
  intro hw hg hc hf hu hi b hb X hx n _ hd
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  let r := (p + 1) * Nat.card Γ
  obtain ⟨hr, hp, hΓ⟩ := DiagonalTwist.degree_choice p hg
  let : NeZero r := ⟨ne_of_gt (Nat.zero_lt_of_lt hr)⟩
  let N := leviJetOrder S n
  obtain ⟨m, hm, q, hq⟩ := large hw hg hc hf r hr hp hΓ N
    (max (DiagonalTwist.splittingDegree r * (r-1) + (N+1) + 1) (N+1+1+r))
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  obtain ⟨s, hs⟩ := DiagonalModel.exists_transverse.{u,v,u} E r N m hm₁ hm₂
  refine ⟨max (max q s) (r * Nat.card D.I), 1, one_pos, ?_⟩
  intro Q _ _ _ hn hperiod _ hsize hinfty
  obtain ⟨hqs, hsize'⟩ := max_lt_iff.mp hsize
  obtain ⟨hq', hs'⟩ := max_lt_iff.mp hqs
  obtain ⟨T⟩ := L.scalarDiagram_nonempty b Q hu hi hW hn hperiod
  obtain ⟨B, hB⟩ := DiagonalModel.exists_fixedDegree E (Q.quotient π hn) p hw hr hp hΓ hsize'
  obtain ⟨J⟩ := B.jet_nonempty ((Q.parameter_integral_iff hn b).mpr hb) (Q.parameter_rep hn hx) N
  have hJ : B.Liftable J := liftable hW hb hx hd
  have : CharP B.k p := (algebraMap B.k Q.K).charP (algebraMap B.k Q.K).injective p
  have hW' : IsUnit (Nat.card D.datum.weylGroup : B.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff B.k p]
  obtain ⟨R⟩ := E.exists_resultant hW'
  obtain ⟨x, hsec, htr⟩ := hs B hs' hB R J hJ
  obtain ⟨c, ⟨hrep, hint, _, ⟨Y, ⟨hy, hmatch⟩, _⟩⟩, _⟩ :=
    J.existsUnique_lift E.endoscopic_matches hW hb hx hd.jet hsec
  have hbound := DiagonalModel.retainedOrder_le hsec hrep hy hmatch.upperDepth (le_leviJetOrder S n)
  obtain ⟨W⟩ := DiagonalModel.branchList_nonempty p hsec hJ
  have hwhole := hq Q hq' hinfty T.data T.normalized T.normalized_rows B hB
    R hsec htr hbound W c hrep hint
  have heq := LocalFactor.equation hf _ T.normalized T.normalized_rows c _ (face Q _) hwhole
  exact ⟨T, T.nearby_of_sectionEquation hW hb hx hd (B := B) (J := J)
    ⟨m, x, hsec, c, hrep, hint, heq⟩⟩

end Langlands.Endoscopy.Weighted.RootInduction
