import Langlands.Endoscopy.Weighted.LocalAuxiliaryBlocks
import Langlands.Endoscopy.Weighted.TameLeviFibre
import Langlands.Endoscopy.Weighted.InducedCharacterProof

/-! # Local Lie models for an auxiliary place in a common action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection
open scoped ValuativeRel

universe u t v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]

namespace InducedDatum
variable {R : Node S} (B : InducedDatum ρ R)

/-- The full root system of the induced datum in ambient coordinates. -/
def quotientChart : LeviQuotientChart D R.val B.H.datum where
  weight := B.restrict.e.symm
  index := B.index
  root i := by rw [← B.root, LinearEquiv.symm_apply_apply]
  pairing i x := by rw [B.pairing, LinearEquiv.apply_symm_apply]

/-- A normalized realization at a new place with the prescribed root datum. -/
structure AtPlace (δ : UnramifiedQuotient K Γ) (e : V ≃ₗ[ℝ] RealCocharacters D) where
  C : LocalLevi δ B.η B.T
  U : LocalLieFamily C (B.frame e)
  normalized : U.Normalized

theorem atPlace_nonempty (δ : UnramifiedQuotient K Γ) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hg : ¬ p ∣ Nat.card Γ) (hd : LeviDirections B.η B.T) :
    Nonempty (B.AtPlace δ e) := by
  obtain ⟨C, U, h⟩ := (localModelInputs δ B.η B.T (B.frame e) p).family
    (fun hp => hw (hp.trans B.quotientChart.weyl_card_dvd)) hg B.levi hd
  exact ⟨⟨C, U, h⟩⟩

end InducedDatum

namespace RootInduction.LocalData
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (hc : E.HasChamber) (δ : UnramifiedQuotient K Γ)

/-- One additional local field with an unramified quotient onto the same
group. The root data in the proper Levi rows are fixed by the retained
models. Only the local realizations change. -/
structure AuxiliaryPlace where
  data : E.LocalData A δ e
  normalized : data.U.Normalized
  induced : ∀ j, (data.Ui j).Normalized
  lower : ∀ N : L.C.invariantCut.Interval, N ≠ ⊤ → ∀ R,
    ∀ hr : (L.C.invariantCut.cuts E).Admits N R,
      (L.lowerModel hw hg hc N R hr).datum.AtPlace δ e

theorem auxiliaryPlace_nonempty [CharP K p] :
    Nonempty (L.AuxiliaryPlace hw hg hc δ) := by
  obtain ⟨Y, hY, hi⟩ := E.normalized_data A hw hg L.C.leviDirections hc
    (localModelInputs δ σ M e p)
    (fun j => localModelInputs δ (A j).η (A j).T ((A j).frame e) p)
    (fun _ U => inducedCharacter E U)
  refine ⟨⟨Y, hY, hi, fun N _ R hr => ?_⟩⟩
  let B := (L.lowerModel hw hg hc N R hr).datum
  exact (B.atPlace_nonempty δ e p hw hg
    (B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))).some

namespace AuxiliaryPlace
variable {L hw hg hc δ} (X : L.AuxiliaryPlace hw hg hc δ)
  (he : InvariantFrame σ e) (b : RegularParameter δ ρ S)

/-- The ordinary block carries the induced character. Each endoscopic
block uses coefficient one before stable subtraction. -/
def toAuxiliary : L.Auxiliary.{u,t,t} hw hg hc he where
  remove := X.data.U.leviBlock X.normalized.integral.pinning L.C.leviDirections he
    (E.image b) (X.data.character b)
  induced j := (X.data.Ui j).leviBlock (X.induced j).integral.pinning
    (E.directions A L.C.leviDirections hc j) (he.induced E A j)
    ((A j).restrict.map b) (fun _ => 1)
  lower N hn R hr :=
    let B := (L.lowerModel hw hg hc N R hr).datum
    let Y := X.lower N hn R hr
    Y.U.leviBlock Y.normalized.integral.pinning
      (B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))
      (B.invariant (he.twist E)) (B.restrict.map b) (fun _ => 1)

end AuxiliaryPlace
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
