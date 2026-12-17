import Langlands.Endoscopy.Weighted.PairedParameter
import Langlands.Endoscopy.Weighted.RegularLabelling

/-! # Simultaneous labelling on the nonstandard graph over two local fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w s

/-- Two single-datum labellings on a common tame grading with the prescribed
map of absolute regular parameters. No compatibility between the labellings is assumed. -/
structure PairedLabelling {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : FieldFrame k F} {E : TameFrame C} (P : TameGrading E) (π : UnramifiedQuotient F Γ) where
  geometricUnits : ToralUnits ψ (SeparableClosure F)
  tameUnits : ToralUnits ψ E.tameField
  transport : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second
  maps : MapsRegularParameters M π geometricUnits transport
  first : RegularParameter π ρ.first M.first → StableLabelSpace π₀ ρ.first M.first
  second : RegularParameter π ρ.second M.second → StableLabelSpace π₀ ρ.second M.second
  first_graph : IsRegularLabelling P first
  second_graph : IsRegularLabelling P second

/-- Both maps on regular stable parameters descend to the same bijection
of stable admissible labels. Every parameter admits a simultaneous match,
and any match on one side is already a match on the other side. -/
def PairedLabellingStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (hk : ToralUnits ψ (AlgebraicClosure k))
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : FieldFrame k F} {E : TameFrame C} {P : TameGrading E} {π : UnramifiedQuotient F Γ}
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {C' : FieldFrame k L} {E' : TameFrame C'} {Q : TameGrading E'} {π' : UnramifiedQuotient L Γ}
    (D : PairedLabelling M π₀ P π) (D' : PairedLabelling M π₀ Q π') : Prop :=
  (∀ l, ToralAdmissible l ↔ ToralAdmissible (transportLabel ψ hk l)) ∧
  (∃ J : StableLabelSpace π₀ ρ.first M.first ≃ StableLabelSpace π₀ ρ.second M.second,
    (∀ f, MapsLabelOrbits M hk f → ∀ z, (J z).val = f z.val) ∧
    (∀ z r, z.val.InPiece r ↔ (J z).val.InPiece r) ∧
    (∀ b, D.second (D.transport b) = J (D.first b)) ∧
    (∀ c, D'.second (D'.transport c) = J (D'.first c))) ∧
  (∀ b, b.Integral ↔ (D.transport b).Integral) ∧
  (∀ c, c.Integral ↔ (D'.transport c).Integral) ∧
  (∀ b c, D.first b = D'.first c ↔ D.second (D.transport b) = D'.second (D'.transport c)) ∧
  ∀ c, ∃ b, D.first b = D'.first c ∧ D.second (D.transport b) = D'.second (D'.transport c) ∧
    (b.Integral ↔ c.Integral) ∧ ((D.transport b).Integral ↔ (D'.transport c).Integral)

end Langlands.Endoscopy.Weighted
