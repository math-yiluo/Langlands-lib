import Langlands.Endoscopy.Weighted.LeviSpectra
import Langlands.Endoscopy.Weighted.TransverseMomentProof

/-! # From generic spectra over the diagonal curve to the local identity -/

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

/-- Generic spectra and open comparisons over the field of constants for every
marked section and the precise list of auxiliary places attached to it. -/
def SpectralPlaces {r : ℕ} [NeZero r] (B : E.DiagonalModel π r) (L : E.LocalData A π e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
    (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (N m : ℕ) : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI := Fintype.ofFinite B.k
  ∀ {Z : ToralPoint D (SeparableClosure F)} {J : B.Jet Z N}
    (R : TameResultant B.k D.datum E.endoscopicDatum) {x} (hx : J.Sections m x)
    (ht : Transverse.{u,v,u} B R x), B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) →
    ∀ (T : B.BranchList p hx) (b : RegularParameter π ρ S), B.Represents x b → b.Integral →
      ∃ (d ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : Fact (ringChar B.k ≠ ℓ)) (φ : PadicAlgCl ℓ →+* ℂ),
        ((LocalData.LocalFactor.product he (T.factors L hw hg hc he H R ht)).blocks h hi).OpenSpectra
          b B.k ℓ φ d

theorem SpectralPlaces.tracePlaces {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
    {hc : E.HasChamber} {he : InvariantFrame σ e} {H : AuxiliaryInputs.{u,v,a,b,c,w} p}
    {h : L.U.Normalized} {hi : ∀ i, (L.Ui i).Normalized} {N m : ℕ}
    (tr : B.SpectralPlaces L hw hg hc he H h hi N m) : B.TracePlaces L hw hg hc he H h hi N m := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let := Fintype.ofFinite B.k
  intro Z J R x hx ht hbound T b hb hbi
  obtain ⟨d, ℓ, hl, hk, φ, hs⟩ := tr R hx ht hbound T b hb hbi
  exact ⟨d, hs.traceCounts (LocalData.LocalFactor.measurableProducts h hi b he _) _⟩

end DiagonalModel

/-- Reduction for all residue fields. The external local inputs are integral
face embeddings and simple base transfer. The transverse moment is automatic. -/
theorem LocalData.standard_of_spectralPlaces (L : E.LocalData A π e)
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
        ∀ H, B.SpectralPlaces T hw hg hc he H h hi N m) :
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
  apply DiagonalModel.SpectralPlaces.tracePlaces
  exact hq Q hsize hinfty T h hi B hB H

end Langlands.Endoscopy.Weighted.RootInduction
