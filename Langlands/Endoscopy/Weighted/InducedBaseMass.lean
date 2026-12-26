import Langlands.Endoscopy.Weighted.DecomposedCharacter
import Langlands.Endoscopy.Weighted.InducedFaceModel
import Langlands.Endoscopy.Weighted.AuxiliaryUnit

/-! # The common unweighted integral in the induced rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie
open scoped ValuativeRel
universe u t v v' w a b c
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

private theorem InducedBlocks.KeptModel.value_face
    {R : Node S} {B : InducedBlocks.{u,u,u} ρ R e} {b : RegularParameter π ρ S}
    (X : B.KeptModel b) (A : B.directions.cut.Interval)
    {B' : InducedBlocks.{u,u,u} ρ (B.datum.nodeAt A) e} (Y : B'.KeptModel b)
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p) :
    B'.keep.value ⊤ = B.keep.value A := by
  apply X.value A Y
  apply InducedBlocks.KeptModel.matches_of_embedding
  exact InducedBlocks.ClassModel.embeddingOfModel _ _ _ hf

namespace InducedDatum
variable {R : Node S} (B : InducedDatum ρ R)

omit [Finite Γ] in
theorem nodeAt_bot (k : InvariantCut B.η B.T) :
    B.nodeAt (⊥ : k.Interval) = ⟨S, Set.Subset.rfl⟩ :=
  Subtype.ext B.push_base

namespace AtPlace
variable {B} (X : B.AtPlace π e) (he : InvariantFrame ρ e) (b : RegularParameter π ρ S)

/-- Ordinary local value with trivial class coefficients. -/
def ordinary : ℂ := X.U.family.value (B.restrict.map b) (fun _ => 1)

private def blocks : InducedBlocks.{u,u,u} ρ R e :=
  let Y := X.U.leviBlock X.normalized.integral.pinning X.C.leviDirections (B.invariant he)
    (B.restrict.map b) (fun _ => 1)
  ⟨B, X.C.leviDirections, B.invariant he, Y, Y⟩

private def model : (X.blocks he b).KeptModel b :=
  ⟨X.C, X.U, X.normalized.integral.pinning, X.normalized.standard, rfl⟩

include he in
theorem ordinary_face (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (A : X.C.invariantCut.Interval) {B' : InducedDatum ρ (B.nodeAt A)}
    (Y : B'.AtPlace π e) :
    Y.ordinary b = (X.U.leviBlock X.normalized.integral.pinning X.C.leviDirections
      (B.invariant he) (B.restrict.map b) (fun _ => 1)).value A := by
  unfold ordinary
  rw [← Y.U.leviBlock_value_top Y.normalized.integral.pinning Y.C.leviDirections
    (B'.invariant he)]
  have hv := InducedBlocks.KeptModel.value_face
    (B := X.blocks he b) (B' := Y.blocks he b) (b := b)
    (X.model he b) A (Y.model he b) hf
  dsimp only [blocks] at hv
  exact hv

include he in
/-- The bottom face gives the same mass in every induced row, including
when the bottom is already the top. -/
theorem mass_eq_base (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    {B₀ : InducedDatum ρ (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B₀.AtPlace π e) :
    (X.U.localBlock (B.restrict.map b) (fun _ => 1)).mass = Y.ordinary b := by
  suffices ∀ {R' : Node S} (B' : InducedDatum ρ R') (Y' : B'.AtPlace π e),
      R' = B.nodeAt (⊥ : X.C.invariantCut.Interval) →
      (X.U.localBlock (B.restrict.map b) (fun _ => 1)).mass = Y'.ordinary b from
    this B₀ Y (B.nodeAt_bot _).symm
  rintro _ B' Y' rfl
  rw [X.ordinary_face he b hf ⊥ Y', LeviBlock.value_bot]
  rfl

end AtPlace
end InducedDatum

namespace RootInduction
variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p]
  {Δ : Type v'} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient K Δ}
  {f : Δ →* Γ} {A : InducedDiagram E}
  {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup}
  {hg : ¬ p ∣ Nat.card Γ} {hc : E.HasChamber}

omit [Finite Γ] in
theorem base_atPlace_nonempty (E : RootInduction ρ σ S M) (h : InvariantCut σ M)
    (δ : UnramifiedQuotient K Δ) (f : Δ →* Γ) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (hc : E.HasChamber) (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ) :
    Nonempty (((admittedDatum (h.admits_base E)).along f).AtPlace δ e) := by
  let B := admittedDatum (h.admits_base E)
  apply (B.along f).atPlace_nonempty δ e p hw hΔ
  exact (B.directions h hc ((h.cuts E).inter (h.admits_base E))).along f

namespace LocalData.DecomposedPlace
variable (X : L.DecomposedPlace hw hg hc δ f)
    (he : InvariantFrame σ e) (hf : LocalFaceModelStatement.{t,v',a,b,c} δ p)
    (b : RegularParameter δ (ρ.comp f) S)
    {B₀ : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B₀.AtPlace δ e)

include he hf in
/-- A single comparison at the base gives all the scalar comparisons
required for the auxiliary place. -/
theorem commonMass_of_base (hne : Y.ordinary b ≠ 0)
    (hm : (X.U.localBlock (E.localImage f b) (X.character b)).mass = Y.ordinary b) :
    X.CommonMass b (X.character b) (Y.ordinary b) where
  nonzero := hne
  original := hm
  induced j := (X.induced j).mass_eq_base ((he.twist E).along f) b hf Y
  lower N hn R hr := (X.lower N hn R hr).mass_eq_base ((he.twist E).along f) b hf Y

end LocalData.DecomposedPlace
end RootInduction
end Langlands.Endoscopy.Weighted
