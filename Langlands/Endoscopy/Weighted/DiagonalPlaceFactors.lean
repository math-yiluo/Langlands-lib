import Langlands.Endoscopy.Weighted.DiagonalBranchList
import Langlands.Endoscopy.Weighted.DiagonalBranchMass

/-! # Local factors from the split and exceptional branches -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial
open scoped ValuativeRel

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

/-- The three local inputs used on auxiliary branches. -/
def AuxiliaryInputs (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharP K p] {Δ : Type u} [Group Δ] [Finite Δ]
    (δ : UnramifiedQuotient K Δ), LocalFaceModelStatement.{u,u,a,b,c} δ p ∧
      SimpleBaseTransferStatement.{u,u,v,a,b,c,w} δ p ∧ TransverseMomentStatement.{u,u,a,b,c,w} δ p

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)

namespace Branch
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type u} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ) (hΔ : ¬ p ∣ Nat.card Δ)
  (hs : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

/-- Use normalized local models for the restriction through the given deck action. -/
def localFactor : L.LocalFactor.{u,u,u} hw hg hc :=
  let X := (L.decomposedPlace_nonempty hw hg hc δ (B.twist.d.comp P.deck) hΔ).some
  (P.measure X hΔ he (H δ).1 (H δ).2.1 R hs).factor hx he (H δ).2.2

theorem localFactor_degree : (P.localFactor L hw hg hc he H hx R hΔ hs).d = P.degree := rfl

theorem localFactor_represents :
    E.endoscopicChart.Represents (point B.data.T (P.values x))
      (P.localFactor L hw hg hc he H hx R hΔ hs).b := by
  let X := (L.decomposedPlace_nonempty hw hg hc δ (B.twist.d.comp P.deck) hΔ).some
  exact (P.measure X hΔ he (H δ).1 (H δ).2.1 R hs).represents hx

end Branch

namespace BranchList
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)

/-- The factor attached to a single place of the exceptional support. -/
def exceptionalFactor (q : ↥(B.exceptionalPlaces hx)) : L.LocalFactor.{u,u,u} hw hg hc :=
  (T.branch q).toBranch.localFactor L hw hg hc he H hx R (T.branch q).tame (T.order ht q).2

theorem exceptionalFactor_degree (q : ↥(B.exceptionalPlaces hx)) :
    (T.exceptionalFactor L hw hg hc he H R ht q).d = B.twist.P.closedDegree true (T.upper q) := rfl

/-- The factor of the marked split branch followed by one factor per exceptional place. -/
def factors : List (L.LocalFactor.{u,u,u} hw hg hc) :=
  B.splitAuxiliary.localFactor L hw hg hc he H hx R
    (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
    ((splitAuxiliary_order hx R).le.trans zero_le_one) ::
    T.places.map (T.exceptionalFactor L hw hg hc he H R ht)

theorem length_factors : (T.factors L hw hg hc he H R ht).length = T.places.length + 1 := by
  rw [factors, List.length_cons, List.length_map]

theorem degrees : (T.factors L hw hg hc he H R ht).map LocalData.LocalFactor.d =
    1 :: T.places.map (fun q => B.twist.P.closedDegree true (T.upper q)) := by
  rw [factors, List.map_cons, List.map_map]
  rfl

end BranchList
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
