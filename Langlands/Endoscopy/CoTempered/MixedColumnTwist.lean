import Langlands.Endoscopy.CoTempered.MixedDiagonalRows
import Langlands.Representation.Classification.BernsteinProductPositivityProof
import Langlands.Representation.Classification.CuspidalScalarNorm
import Langlands.ClassFieldTheory.Local.NormOrderProof

/-! # Reversal of the scalar weight under the pinned twist -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Langlands.Classification Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure PadicField.TopologicalData BaseChange
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E)

/-- The representative of `τ`, after aligning ranks, is equivalent to the pullback
of the representative of `ρ` by the pinned twist. -/
def RowContext.Matched (ρ τ : (fieldData F E).CuspidalDatum.{max u l,u}) : Prop :=
  letI := (fieldData F E).topology
  ∃ h : τ.rank = ρ.rank,
    let A : SupercuspidalRep.{u,max u l} (F := E.field) (n := ρ.rank) := h ▸ τ.representative
    Nonempty (A.obj.representation.Equiv
      (ρ.representative.obj.representation.comp (glTwist r.σ ρ.rank r.square).toMonoidHom))

namespace RowContext

private abbrev onUnits : E.fieldˣ →* E.fieldˣ := Units.map r.σ.toAlgHom.toMonoidHom

private theorem twist_scalar (n : ℕ) (a : E.fieldˣ) :
    glTwist r.σ n r.square (scalar a) = scalar (r.onUnits a)⁻¹ := by
  have ha : entrywiseAut r.σ n (scalar a) = scalar (r.onUnits a) := by
    ext i j
    rw [entrywiseAut_apply_apply]
    simp [GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply, onUnits, apply_ite r.σ]
  have hi : inverseTranspose n E.field (scalar (r.onUnits a)) = scalar (r.onUnits a)⁻¹ := by
    apply Units.ext
    change (↑((scalar (r.onUnits a) : GeneralLinear n E.field)⁻¹) :
      Matrix (Fin n) (Fin n) E.field).transpose = _
    rw [← map_inv]
    simp only [GeneralLinear.scalar, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_transpose]
  rw [glTwist_apply, ha, hi, ← Matrix.GeneralLinearGroup.scalar_commute,
    mul_inv_cancel_right]

private theorem abs_onUnits (a : E.fieldˣ) :
    (fieldData F E).normalizedAbs (r.onUnits a) = (fieldData F E).normalizedAbs a := by
  let K := E.asPadicField (p := p)
  let := K.algebra
  let : IsScalarTower (Padic p) F.Carrier K.Carrier := IsScalarTower.of_algebraMap_eq' rfl
  rw [← LocalClassField.normalizedAbs_relative_norm F K F.canonicalTopologicalData,
    ← LocalClassField.normalizedAbs_relative_norm F K F.canonicalTopologicalData]
  exact congrArg _ (Algebra.norm_eq_of_algEquiv r.σ a)

variable {r} {ρ τ : (fieldData F E).CuspidalDatum.{max u l,u}}

theorem Matched.scalar (h : r.Matched ρ τ) (a : E.fieldˣ) :
    τ.scalarCharacter a = (ρ.scalarCharacter (r.onUnits a))⁻¹ := by
  let := (fieldData F E).topology
  obtain ⟨n,hn,x⟩ := ρ
  obtain ⟨m,hm,y⟩ := τ
  obtain ⟨he,⟨e⟩⟩ := h
  change m = n at he
  subst m
  let X : (fieldData F E).CuspidalDatum.{max u l,u} := ⟨n,hn,x⟩
  let Y : (fieldData F E).CuspidalDatum.{max u l,u} := ⟨n,hm,y⟩
  let ω := (X.scalarCharacter.comp r.onUnits)⁻¹
  have hω : HasScalarCharacter (X.representative.obj.representation.comp
      (glTwist r.σ n r.square).toMonoidHom) GeneralLinear.scalar ω := by
    intro z v
    change X.representative.obj.representation (glTwist r.σ n r.square (GeneralLinear.scalar z)) v = _
    rw [r.twist_scalar, X.scalarCharacter_acts, map_inv]
    rfl
  change Y.scalarCharacter a = (X.scalarCharacter (r.onUnits a))⁻¹
  rw [Y.scalarCharacter_eq_of_isRepresentedBy _ Y.isRepresentedBy_representative ω
    (hω.of_injective e.toIntertwiningMap e.injective)]
  rfl

theorem Matched.norm (h : r.Matched ρ τ) :
    τ.scalarUniformizerNorm = ρ.scalarUniformizerNorm⁻¹ := by
  let := (fieldData F E).topology
  obtain ⟨d,ω,hω,hd⟩ := BernsteinProductPositivity.exists_hasBernsteinCentralExponent
    (fieldData F E) ρ.representative.obj ρ.representative.property.1
  rw [CuspidalDatum.scalarUniformizerNorm,CuspidalDatum.scalarUniformizerNorm,h.scalar,
    ρ.scalarCharacter_eq_of_isRepresentedBy _ ρ.isRepresentedBy_representative ω hω,
    Units.val_inv_eq_inv_val,norm_inv,hd,hd,r.abs_onUnits]

theorem Matched.log_norm (h : r.Matched ρ τ) :
    Real.log τ.scalarUniformizerNorm = -Real.log ρ.scalarUniformizerNorm := by
  rw [h.norm,Real.log_inv]

end RowContext
end Langlands.Endoscopy.CoTempered.MixedOperators
