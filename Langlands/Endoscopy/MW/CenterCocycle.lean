import Langlands.Endoscopy.MW.CenterEvaluation
import Langlands.Endoscopy.MW.DualProduct

/-! # Central cocycles of a twisted Levi in common torus coordinates -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Parameter Generic Data

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- Coordinates on the two centers in a common dual torus, with the Weil
action on the Levi center factored through the given based action. -/
structure LeviCenterChart (M : DualSubgroup L) (S : StandardLevi H Γ) where
  torus : DualTorus H →* ComplexGL L.n
  injective : Function.Injective torus
  ambient : (dualCentre H).map torus = center L.toMatrixLGroup
  levi : S.center.map torus = center M.model.toMatrixLGroup
  onto : ∀ w : W, ∃ x ∈ M.group, x.2 = w
  quotient : W →* Γ
  surjective : Function.Surjective quotient
  action : ∀ x ∈ M.group, ∀ t ∈ S.center,
    torus (dualAction H (S.ρ (quotient x.2)).val t) = x.1 * torus t * x.1⁻¹

/-- Restriction of the class of the ambient cocycle to the Levi is
injective. The translates giving ambient central values form one coset. -/
def CenterCocycleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (M : DualSubgroup L) {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
    (S : StandardLevi H Γ) (_ : LeviCenterChart M S),
    (∀ a : W → ComplexGL L.n,
      IsCocycle L.toMatrixLGroup a ↔ IsCocycle M.model.toMatrixLGroup a ∧
        ∀ w, a w ∈ center L.toMatrixLGroup) ∧
    (∀ a b : W → ComplexGL L.n, (∀ w, a w ∈ center L.toMatrixLGroup) →
      (∀ w, b w ∈ center L.toMatrixLGroup) →
      (Cohomologous L.toMatrixLGroup a b ↔ Cohomologous M.model.toMatrixLGroup a b)) ∧
    ∀ (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
      ∀ D : EndoscopicDatum M.model a, ∃ z ∈ center M.model.toMatrixLGroup,
        (∀ x ∈ D.group, (z * D.s) * x.1 * (z * D.s)⁻¹ = a x.2 * x.1) ∧
        ∀ t ∈ center M.model.toMatrixLGroup,
          (∀ x ∈ D.group, (t * (z * D.s)) * x.1 * (t * (z * D.s))⁻¹ * x.1⁻¹ ∈
            center L.toMatrixLGroup) ↔
          ∃ v ∈ M.fixedCenter, t * v⁻¹ ∈ center L.toMatrixLGroup

end Langlands.Endoscopy.MW
