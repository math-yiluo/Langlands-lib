import Langlands.AllField.Representation.Unitary.SupercuspidalUnitaryTwistStatement
import Langlands.AllFieldBZ.Representation.Unitary.SupercuspidalRealUnitarizationProof

/-!
# Proof that supercuspidal representations of `GL_n` are real twists of unitarizable ones

The object-level real unitarization `Langlands.AllFieldBZ.supercuspidalRepRealUnitarization`
gives a real `t` such that the twist `ρ ⊗ |det|^t` is unitarizable; it is again irreducible and
supercuspidal, and `ρ` is its twist by `|det|^(-t)` on the same carrier. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.AllField

open scoped NNReal
open Langlands.GeneralLinear

universe u r

/-- Every irreducible supercuspidal smooth representation of `GL_n(F)`, `n > 0`, is a real
determinant twist of an irreducible supercuspidal unitarizable one. -/
theorem supercuspidalUnitaryTwist : SupercuspidalUnitaryTwistStatement.{u,r} := by
  intro F _ T
  let := T.topology
  intro n hn ρ hirr hsc
  let P : AllFieldBZ.LocalFieldPackage.{u} := AllFieldBZ.LocalFieldPackage.ofField F
  let T' : P.TopologicalData := T
  let : TopologicalSpace P.Carrier := T'.topology
  let A : SupercuspidalRep.{u,r} (F := P.Carrier) (n := n) := ⟨ρ, hirr, hsc⟩
  obtain ⟨t, hu, -⟩ := AllFieldBZ.supercuspidalRepRealUnitarization P T' n hn A
  let B := SupercuspidalRep.twist (T'.determinantPowerCharacter n t)
    (T'.isOpen_ker_determinantPowerCharacter n t)
    (T'.ker_determinant_le_ker_determinantPowerCharacter n t) A
  refine ⟨B.obj, -t, B.property.1, B.property.2, hu, LinearEquiv.refl ℂ ρ, fun g v => ?_⟩
  have hx : (0 : ℝ) < ((T.determinantNorm n g : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (T.determinantNorm n g).ne_zero)
  change ρ.representation g v =
    ((((T.determinantNorm n g : ℝ≥0) : ℝ) ^ (-t) : ℝ) : ℂ) •
      ((((T.determinantNorm n g : ℝ≥0) : ℝ) ^ t : ℝ) : ℂ) • ρ.representation g v
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_smul]

end Langlands.AllField
