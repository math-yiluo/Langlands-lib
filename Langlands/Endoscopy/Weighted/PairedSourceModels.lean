import Langlands.Endoscopy.Weighted.LocalModel
import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.PairedMatching

/-! # Unramified paired families on prescribed diagrams -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction

universe a x y b z t g u w

/-- The geometric inputs at exactly the rows of a given stable diagram. -/
def StableLieFamily.ModelInputs {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
    (R : InducedDiagram (trivial h))
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  ∀ i, LocalModelInputs π (R i).η (R i).T ((R i).frame e) p

/-- One rational Levi cut and chamber suffice for both prescribed diagrams.
The prime bound also excludes the order of the common splitting quotient. -/
def PairedSourceModelsStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters A) (R : InducedDiagram (trivial M.levi₁))
    (S : InducedDiagram (trivial M.levi₂)) : Prop :=
  LeviDirections ρ.first M.first → LeviDirections ρ.second M.second ∧
  (max (pairedPrimeBound ψ) (Nat.card Γ) < p →
    StableLieFamily.ModelInputs R π e p →
    StableLieFamily.ModelInputs S π (e.trans (realPush ψ)) p →
    ∃ (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
      U.A = R ∧ W.A = S ∧ U.Unramified ∧ W.Unramified ∧
      (∀ i, (U.Ui i).Standard) ∧ (∀ i, (W.Ui i).Standard))

end Langlands.Endoscopy.Weighted
