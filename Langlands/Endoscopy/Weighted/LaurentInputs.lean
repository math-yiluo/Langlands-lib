import Langlands.Endoscopy.Weighted.RegularGeometry
import Langlands.Endoscopy.Weighted.GoodPrimeProof

/-! # Lie inputs over one Laurent series field -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection GeometricLie RootInduction ValuativeRel Langlands.Ngo.Nonstandard

universe v w e k a b d s t u z r
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel

/-- Integral standard Lie equations on the comparison field through rank `N`. -/
def StandardLaurentInput (κ : Type) [Field κ] [Finite κ] (N : ℕ) : Prop :=
  ∀ {Γ : Type} [Group Γ] [Finite Γ] {D : BasedDatum.{0,0,0}},
    Module.finrank ℤ D.X ≤ N →
    ∀ {π : UnramifiedQuotient (LaurentSeries κ) Γ} {ρ σ : Γ →* D.datum.Aut}
      {S M : Set D.I} {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
      {E : RootInduction ρ σ S M} {A : InducedDiagram E} (Y : E.LocalData A π e)
      (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries κ) p], StandardLocalIdentity Y p

/-- Integral paired Lie equations on the comparison field through rank `N`. -/
def PairedLaurentInput (κ : Type) [Field κ] [Finite κ] (N : ℕ) : Prop :=
  ∀ {Γ : Type} [Group Γ] [Finite Γ] {A B : BasedDatum.{0,0,0}},
    Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
    ∀ {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
      {π : UnramifiedQuotient (LaurentSeries κ) Γ} {V : Type r}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {e : V ≃ₗ[ℝ] RealCocharacters A} (L : StableLieFamily M.levi₁ π e)
      (R : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) (p : ℕ)
      [Fact p.Prime] [CharP (LaurentSeries κ) p], PairedLocalIdentity M L R p

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} {N p : ℕ}

local notation "𝕜" => LocalField.ResidueField U.F

namespace CompactLieData.LocalModels
variable {P : CompactLieData.{0,u,v,w,a,b,e,e,k} U p}
  (T : LocalModels.{u,v,w,a,b,e,e,k,r} P N)

theorem standard_of_laurent (h : StandardLaurentInput.{r} 𝕜 N) : T.StandardSource := by
  intro L hL Y q _ _
  exact h ((BarredLieRow.LocalModel.placed_rank (P.C.barred L)).trans T.barred) Y q

theorem paired_of_laurent (h : PairedLaurentInput.{r} 𝕜 N) : T.PairedSource := by
  intro x L R _ _ q _ _
  obtain ⟨h₁, h₂⟩ := P.pair_ranks T.twisted x
  exact h h₁ h₂ (P.pair x).M L R q

end CompactLieData.LocalModels

namespace Unramified.RegularGeometry
variable [CharZero U.F] {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  (G : RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

theorem standard_of_laurent (h : StandardLaurentInput.{r} 𝕜 N) : G.StandardSource := by
  cases G with
  | compact B => exact ⟨B.models.standard_of_laurent h, fun n => (B.induced n).standard_of_laurent h⟩
  | _ => trivial

theorem paired_of_laurent (h : PairedLaurentInput.{r} 𝕜 N) : G.PairedSource := by
  cases G with
  | compact B => exact ⟨B.models.paired_of_laurent h, fun n => (B.induced n).paired_of_laurent h⟩
  | _ => trivial

end Unramified.RegularGeometry

/-- Sufficient residue bound for the rank tests in the field comparison. -/
theorem good_of_eventualBound (hp : p.Prime) (h : eventualBound N < p) :
    2 < p ∧ WaldspurgerGood N p := by
  have hm : 0 < minorBound N := by unfold minorBound; positivity
  refine ⟨?_, hp, ?_, fun m n hn R => rootPrimeTests_of_lt hn h R⟩ <;>
    unfold eventualBound at h <;> omega

end Langlands.Endoscopy.Weighted
