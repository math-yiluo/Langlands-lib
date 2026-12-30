import Langlands.Stabilization.StandardModel.SiteLevi
import Langlands.Stabilization.StandardModel.ComponentSigns

/-! # The determinant obstruction at the opposite singleton site -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Coefficient

universe i w u j v t z

/-- On a single symplectic double, the alternate sign would give a special
orthogonal group with odd block dimension. -/
def WeakGlobalization.LocalData.OddOrthogonal {I : Type i} [Fintype I]
    {W : Type w} [Group W] [TopologicalSpace W] (D : LocalData I W) : Prop :=
  D.series = .arthur ∧ D.target = true ∧ ∀ a, ¬ Even (D.rank a : ℕ)

/-- Vanishing before taking the scalar relation, with its consequences on
any parameter having this unbarred determinant description. -/
def CriticalTrace.ConnectedSigns {I : Type i} [Fintype I] (S : Signs I) : Prop :=
  (∀ a : S.raw, a.val = 0) ∧
  ∀ {W₀ : Type t} [Group W₀] {L : MatrixLGroup W₀} {P : Type z} [Group P]
    {ψ : ParameterImage L P}, Determinants S ψ →
      neutral ψ.centralizer = ψ.centralizer ∧ Subsingleton ψ.Components

/-- The raw simultaneous reflection test at the opposite site. -/
def CriticalOddStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    (D : LocalData I W), D.signs.Pattern .symplecticDouble → Fintype.card I = 1 →
    CriticalTrace.ConnectedSigns.{i,t,z} D.signs ∧
    ∀ {C : CuspidalData.{u}} {J : Type j} {Ω : Type v} [AddCommGroup Ω]
      (U : SiteParity.Data C J Ω) (e b : J), U.target e = D.target →
      U.character b = U.character e → b ≠ e →
      let S := SiteLevi.signsAt D (U.target b)
      S.Pattern .regular ∧
      ((∃ a : S.raw, ∀ k, a.val k = 1) ↔ ¬ D.OddOrthogonal) ∧
      (¬ D.OddOrthogonal → S.special = true → ∀ k, Even (S.dim k)) ∧
      (D.OddOrthogonal → U.target b = false ∧ S.special = true ∧
        CriticalTrace.ConnectedSigns.{i,t,z} S)

end Langlands.Endoscopy.Tempered
