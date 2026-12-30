import Langlands.Global.EvenOrthogonalChamberLocalization
import Langlands.Endoscopy.GenericIntertwining.ClassicalInducingModel
import Langlands.Group.GL.IntegralSubgroup

/-!
# Extending a special maximal compact from the residual even orthogonal group

The block Levi is a product of general linear groups and a smaller special
orthogonal group. The extension is required to work for the specified compact
of that smaller group and the standard integral subgroups of the linear blocks.
-/

noncomputable section

universe u

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord points IsBlockLeviProduct)
open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} (du : F.Carrierˣ)

/-- The identity-lattice stabilizer in the local special orthogonal matrix model. -/
def localIntegralSubgroup (m : ℕ) : Subgroup (points m du) :=
  (_root_.Langlands.GeneralLinearGroup.integralSubgroup (Coord m)
    (ValuativeRel.valuation F.Carrier).integer).comap (points m du).subtype

/-- A special maximal compact giving Iwasawa decompositions for the labelled
chambers and the specified compact on the standard Levi. -/
def IsSpecialCompactExtension (c : EvenOrthogonal.Cuts m)
    (H : Subgroup (points (m - c.last) du)) (U : Subgroup (points m du)) : Prop :=
  IsSpecialMaximalCompact F m du U ∧
  (∀ Q ∈ localChamberParabolics F du c, ∀ g : points m du,
    ∃ q ∈ Q.P, ∃ k ∈ U, g = q * k) ∧
  ∃ e : (c.Blocks F.Carrier × points (m - c.last) du) ≃*
      (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M,
    IsBlockLeviProduct F (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du) e.toMonoidHom ∧
    ∀ (a : c.Blocks F.Carrier) (h : points (m - c.last) du),
      (e (a, h)).val ∈ U ↔
        (∀ j : c.ends, a j ∈ _root_.Langlands.GeneralLinearGroup.integralSubgroup
          (Fin (c.width j)) (ValuativeRel.valuation F.Carrier).integer) ∧ h ∈ H

/-- Local compact extension for a flag without a wing. At odd residue
characteristic and unit discriminant an integral residual compact can be
extended by the integral compact of the ambient group. -/
def EvenOrthogonalCompactExtensionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (du : F.Carrierˣ)
    (c : EvenOrthogonal.Cuts m) (H : Subgroup (points (m - c.last) du)),
    IsSpecialMaximalCompact F (m - c.last) du H →
    ∃ U : Subgroup (points m du), IsSpecialCompactExtension F du c H U ∧
      (p ≠ 2 → du.val ∈ (ValuativeRel.valuation F.Carrier).integer →
        (du⁻¹).val ∈ (ValuativeRel.valuation F.Carrier).integer →
        H = localIntegralSubgroup F du (m - c.last) → U = localIntegralSubgroup F du m)

end Langlands.Global.EvenOrthogonalGroupScheme
