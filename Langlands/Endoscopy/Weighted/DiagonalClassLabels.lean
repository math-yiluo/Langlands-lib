import Langlands.Endoscopy.Weighted.DiagonalBranchClass
import Langlands.Endoscopy.Weighted.DiagonalPlaceFactors
import Langlands.Endoscopy.Weighted.PlaceClassLabels

/-! # The original chamber product with global degree-zero class labels -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial
open scoped ValuativeRel

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

open LocalData.LocalFactor
namespace FiniteLift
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
  {F₀ E₀ : Type u} [Field F₀] [Field E₀]
  [Algebra (B.twist.P.deckFixed true) F₀] [IsFractionRing (B.twist.P.deckFixed true) F₀]
  [Algebra (B.twist.P.rationalPatch true) E₀] [IsFractionRing (B.twist.P.rationalPatch true) E₀]
  [Algebra F₀ E₀] [IsScalarTower (B.twist.P.deckFixed true) F₀ E₀] [Algebra B.k F₀]
  (U : B.FiniteLift F₀ E₀ x)

section OnePlace
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type u} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ) (hΔ : ¬ p ∣ Nat.card Δ)
  (hs : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

/-- The degree-zero invariant and its evaluation for the actual branch factor. -/
def branchClassMap : (P.localFactor L hw hg hc he H hx R hΔ hs).ClassMap U.classCharacter :=
  let W := P.localFactor L hw hg hc he H hx R hΔ hs
  have hb := P.localFactor_represents L hw hg hc he H hx R hΔ hs
  ⟨U.branchClass P hx W.X hb, U.eval_branchClass P hx W.X hb⟩

end OnePlace

variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)

theorem classMap_nonempty (W : L.LocalFactor.{u,u,u} hw hg hc)
    (hW : W ∈ T.factors L hw hg hc he H R ht) : Nonempty (W.ClassMap U.classCharacter) := by
  rw [BranchList.factors, List.mem_cons, List.mem_map] at hW
  rcases hW with rfl | ⟨q, _, rfl⟩
  · exact ⟨U.branchClassMap L hw hg hc he H hx R B.splitAuxiliary
      (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
      ((splitAuxiliary_order hx R).le.trans zero_le_one)⟩
  · exact ⟨U.branchClassMap L hw hg hc he H hx R (T.branch q).toBranch
      (T.branch q).tame (T.order ht q).2⟩

/-- The original row of the diagonal product, labelled by sums of global classes. -/
def originalClassLabels (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b) :
    (cellsProducts he (T.factors L hw hg hc he H R ht) h hi b).original.ClassLabels U.classCharacter
      (L.U.halfDensity (E.image b) * ((T.factors L hw hg hc he H R ht).map originalFactor).prod) :=
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  originalProducts he U.classCharacter (T.factors L hw hg hc he H R ht) h hi b
    (U.distinguishedClass hW hb (L.isCharacter b))
    (U.eval_distinguishedClass hW hb (L.isCharacter b))
    (fun W hW => (U.classMap_nonempty L hw hg hc he H R T ht W hW).some)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
