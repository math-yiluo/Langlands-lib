import Langlands.Endoscopy.Weighted.DiagonalBranchRestriction
import Langlands.Endoscopy.Weighted.DiagonalInfinityLift
import Langlands.Endoscopy.Weighted.DiagonalLocalLift

/-! # A local toral lift with the restricted action at every auxiliary branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type*} [Group Δ] [Finite Δ]
    {ε : UnramifiedQuotient K Δ} [Algebra B.k (SeparableClosure K)] (P : B.Branch ε)

local notation "Ω" => SeparableClosure K

/-- A regular vector over the branch with the action induced from the finite lift. -/
structure BranchLift where
  vector : ToralPoint D Ω
  regular : ToralRegular vector
  image : R.endoscopicChart.point B.k vector = point B.data.T (P.values x)
  restriction : Gal(Ω/K) →* Gal(U.T/F)
  projection (τ) : B.projection F E U.T (restriction τ) = B.twist.d (P.deck (ε.proj τ))
  evaluate (τ) (χ) : vector (U.lift.descent.action (restriction τ) χ) = τ (vector χ)

private theorem branchLift_of_vector
    [Algebra (B.twist.P.deckFixed P.side) F] [IsFractionRing (B.twist.P.deckFixed P.side) F]
    [Algebra (B.twist.P.rationalPatch P.side) E] [IsFractionRing (B.twist.P.rationalPatch P.side) E]
    [IsScalarTower (B.twist.P.deckFixed P.side) F E]
    [Algebra (B.twist.P.rationalPatch P.side) U.T]
    [IsScalarTower (B.twist.P.rationalPatch P.side) E U.T]
    [IsScalarTower B.k (B.twist.P.rationalPatch P.side) U.T]
    (hp : B.twist.P.deckProj P.side F E U.T = B.twist.P.deckProj true F E U.T)
    (Y : ToralPoint D U.T) (hr : ToralRegular Y)
    (hi : R.endoscopicChart.point B.k Y = B.twist.P.genericPoint P.side U.T B.data.T x)
    (he : ∀ (g : Gal(U.T/F)) χ, Y (U.lift.descent.action g χ) = g (Y χ)) :
    Nonempty (U.BranchLift P) := by
  let i := P.extensionAlg F E U.T
  refine ⟨⟨i.toRingHom.toAddMonoidHom.toIntLinearMap.comp Y,
    fun j => (map_ne_zero i).mpr (hr j), ?_, P.restriction F E U.T, ?_, ?_⟩⟩
  · rw [LeviQuotientChart.point_comp, hi]
    exact P.extensionAlg_point F E U.T x
  · intro τ
    change B.twist.d (B.twist.P.deckProj true F E U.T _) = _
    rw [← hp, P.deckProj_restriction]
  · intro τ χ
    change P.extensionMap F E U.T (Y (U.lift.descent.action _ χ)) = _
    rw [he, P.restriction_apply]
    rfl

theorem infinityVector_regular (m : ℕ) : ToralRegular (U.infinityVector m) := by
  intro i
  exact mul_ne_zero ((map_ne_zero (algebraMap E U.T)).mpr
    (inv_ne_zero (B.twist.P.dilationFactor_ne_zero E m))) (U.lift.regular i)

theorem infinityVector_evaluate (m : ℕ) (g : Gal(U.T/F)) (χ : D.X) :
    U.infinityVector m (U.lift.descent.action g χ) = g (U.infinityVector m χ) := by
  simp only [infinityVector, LinearMap.smul_apply, smul_eq_mul, map_mul,
    U.lift.descent.evaluate, B.twist.P.deckProj_apply true F E U.T,
    DiagonalPencil.dilationFactor, map_inv₀, map_pow, DiagonalPencil.deckEquiv_apply,
    DiagonalPencil.rationalDeck_parameter]

variable {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N}
    (hx : J.Sections m x)

include hx in
theorem branchLift_nonempty : Nonempty (U.BranchLift P) := by
  cases P with
  | mk side deck chart injective integral equivariant degree cardinality =>
    cases side
    · have h : false ≠ true := by decide
      let := (B.twist.P.otherChart h E).toAlgebra
      let := (B.twist.P.otherBase h F E).toAlgebra
      have := B.twist.P.otherChart_fraction h E
      have := B.twist.P.otherBase_fraction h F E
      have := B.twist.P.otherBase_tower h F E
      have : IsScalarTower (B.twist.P.rationalPatch false) E U.T :=
        IsScalarTower.of_algebraMap_eq' rfl
      exact U.branchLift_of_vector _ (B.twist.P.deckProj_other h F E U.T)
        (U.infinityVector m) (U.infinityVector_regular m) (U.infinityVector_image hx)
        (U.infinityVector_evaluate m)
    · exact U.branchLift_of_vector _ rfl U.lift.vector U.lift.regular U.lift.image
        U.lift.descent.evaluate

namespace BranchLift
variable {U P} (Y : U.BranchLift P)

/-- Toral action over the local field before enlargement from the endoscopic roots. -/
def localAction : ToralGaloisAction ((ρ.comp (B.twist.d.comp P.deck)).comp ε.proj) S Y.vector where
  action := U.lift.descent.action.comp Y.restriction
  coset τ := by
    have h := U.lift.descent.coset (Y.restriction τ)
    rw [MonoidHom.comp_apply, Y.projection] at h
    exact h
  evaluate := Y.evaluate

theorem orbit (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {b : RegularParameter ε (ρ.comp (B.twist.d.comp P.deck)) S}
    (hb : R.endoscopicChart.Represents (point B.data.T (P.values x)) b) :
    toralOrbit S Y.vector = b.val := by
  obtain ⟨X, hX⟩ := toralOrbit_surjective S b.val
  have hf := R.endoscopicChart.regularFibres_of_unit B.k hW
  have hd : point B.data.T (P.values x) (Ngo.rootDiscriminant B.k R.endoscopicDatum) ≠ 0 := by
    rw [← Y.image, LeviQuotientChart.point_discriminant]
    exact ToralPoint.leviProduct_ne_zero Y.regular
  exact ((hf _ hd).2 Y.vector X Y.image (hb X hX)).trans hX

end BranchLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
