import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.PairedParameter
import Langlands.Endoscopy.Weighted.ParameterPrime
import Langlands.Endoscopy.Weighted.ReductionHaar

/-! # A simultaneous system of local measures on the regular graph -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard RootInduction

universe u

namespace StableLieFamily

variable {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {σ : Γ →* A.datum.Aut} {S : Set A.I} {h : IsLevi A σ S}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} (U : StableLieFamily h π e)

/-- A measure choice at every node and every parameter of that node. -/
abbrev MeasureSystem := ∀ (i : (trivial h).Row) (b : RegularParameter π (U.A i).η (U.A i).T),
  ((U.Ui i).family.data b).Measures

/-- Retain all geometric data and replace only the measures. -/
def withMeasures (m : U.MeasureSystem) : StableLieFamily h π e :=
  { U with Ui := fun i => { U.Ui i with measures := m i } }

/-- The family uses a common reduction measure throughout the stable sum. -/
def ReducedAt (p : RegularParameter π σ S) : Prop :=
  ∃ X, toralOrbit S X = p.val ∧ ∃ (R : U.Chart p X) (dt : pointMeasure R.T),
    ReductionHaar (U.coordinates R) R.hm.1 dt ∧ U.Uses R dt

end StableLieFamily

/-- Choose measures simultaneously, without assuming that the given measures
are compatible or that the integral equations hold. -/
def PairedLocalMeasuresStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (ht : ParameterUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second) : Prop :=
  GoodPrime ψ (ringChar (LocalField.ResidueField F)) → MapsRegularParameters M π ht.1 j →
  ∃ (m : U.MeasureSystem) (n : W.MeasureSystem),
    ((U.withMeasures m).Unramified ↔ U.Unramified) ∧
    ((W.withMeasures n).Unramified ↔ W.Unramified) ∧
    (∀ p, (U.withMeasures m).ReducedAt p) ∧ (∀ r, (W.withMeasures n).ReducedAt r) ∧
    ∀ p, PairedAt M (U.withMeasures m) (W.withMeasures n) p (j p)

end Langlands.Endoscopy.Weighted
