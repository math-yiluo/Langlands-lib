import Langlands.Endoscopy.Tempered.EvenLeviTopologyStatement
import Langlands.Endoscopy.Tempered.SplitBCWhittakerRestrictionStatement
import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GeneralLinear Whittaker EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u g

/-- Transport the rational reflection action to the group of matrix points. -/
def matrixReflection {F : Type u} [Field F] [NeZero (2 : F)] (m : ℕ) (d : Fˣ) :
    points m d ≃* points m d :=
  ((Comparison.specialEquiv m d).symm.trans (action m d (-1))).trans
    (Comparison.specialEquiv m d)

/-- When all axes are paired GL blocks there is no residual character. -/
def IsWingDatum {F : Type u} [Field F] {m : ℕ} (c : Cuts m)
    (ψ : AddChar F ℂ) {G : Type g} [Group G] (U : Subgroup G) (χ : U →* ℂˣ)
    (e : c.finish.Blocks F → G) : Prop :=
  (∀ a, e a ∈ U ↔ ∀ i, a i ∈ upperUnipotent (c.finish.width i) F) ∧
  ∀ (a : ∀ i, ↥(upperUnipotent (c.finish.width i) F))
    (hu : e (fun i => (a i).val) ∈ U),
    χ ⟨_, hu⟩ = ∏ i, entrywiseCharacter ψ (c.finish.width i) (a i)

/-- Restriction to the connected Levi in either chart, together with
invariance of the pinned datum under the residual reflection. -/
def EvenWhittakerRestrictionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (ψ : AddChar F.Carrier ℂ),
    PreservesCharacter (matrixReflection m d).toMonoidHom
      (unipotent m d) (whittaker m d ψ) ∧
    (∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
      ∀ e, IsEvenBlockChart F s e →
        IsBlockDatum s.cuts ψ (unipotent m d) (whittaker m d ψ)
          (unipotent (m - s.cuts.last) d) (whittaker (m - s.cuts.last) d ψ)
          (fun a h => (e (a, h)).val)) ∧
    ∀ (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}),
      ∀ e, IsEvenWingChart F (d := d) c r e →
        IsWingDatum c ψ (unipotent m d) (whittaker m d ψ) (fun a => (e a).val)

end Langlands.Endoscopy.Tempered
