import Langlands.Endoscopy.MW.CenterCocycle
import Langlands.Endoscopy.MW.CenterQuotient
import Langlands.Endoscopy.MW.EllipticFiniteness

/-! # Equivalences induced by the fixed Levi center -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Parameter Generic Data

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W} {M : DualSubgroup L}
  {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {S : StandardLevi H Γ}

/-- Compatibility of the matrix twist with the based action on the fixed center. -/
def LeviCenterChart.RespectsTwist (c : LeviCenterChart M S) (t : LeviTwist S) : Prop :=
  ∀ x : S.fixed, c.torus (t.action x).val = L.twist * c.torus x.val * L.twist⁻¹

/-- The quotient of fixed central parameters by ambient central translations
and conjugation by the fixed Levi center. -/
def LeviTwist.parameterClass (t : LeviTwist S) :=
  QuotientGroup.mk' ((LocalDuality.pinnedFixedCentre H S.ρ).comap S.fixed.subtype ⊔
    t.difference.range)

/-- MW I.3.3, equivalences of the product data from central translations. -/
def CentralEquivalenceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (M : DualSubgroup L) {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
    (S : StandardLevi H Γ) (c : LeviCenterChart M S) (t : LeviTwist S),
    c.RespectsTwist t →
    S.fixed.map c.torus = M.fixedCenter ∧
    t.difference.ker.map (c.torus.comp S.fixed.subtype) = M.jointCenter ∧
    ∀ {a : W → ComplexGL L.n} (D : EndoscopicDatum M.model a)
      (s : ComplexGL L.n), s * L.twist⁻¹ ∈ M.model.dual →
      ∀ (x y : S.fixed) (E F : EndoscopicDatum L a),
        E.s = c.torus x.val * s → F.s = c.torus y.val * s →
        (E.group : Set _) = dualProduct L E.s D.group →
        (F.group : Set _) = dualProduct L F.s D.group →
        (t.parameterClass x = t.parameterClass y ↔
          ∃ g ∈ M.fixedCenter, E.IsEquivalence F g) ∧
        (∀ g ∈ M.fixedCenter, E.IsEquivalence F g ↔
          ∃ z ∈ center L.toMatrixLGroup, g * E.s * g⁻¹ = z * F.s) ∧
        (t.parameterClass x = t.parameterClass y → (E.IsElliptic ↔ F.IsElliptic))

end Langlands.Endoscopy.MW
