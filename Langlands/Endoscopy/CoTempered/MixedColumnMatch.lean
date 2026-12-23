import Langlands.Endoscopy.CoTempered.MixedWeilColumns
import Langlands.Endoscopy.CoTempered.MixedColumnTwist
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Correspondence.SupercuspidalOperationRealization

/-! # Dual Weil columns under the pinned twist, untwisted case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence AssemblyWellDefined PadicField.TopologicalData
open GeneralLinear Shimura.KottwitzDual
universe u t l w
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Gelfand–Kazhdan for the pinned twist: conjugating the inverse transpose by the
signed antidiagonal matrix does not change the class of the pullback. -/
theorem twist_equiv_smoothContragredient {N : ℕ} (hN : 0 < N)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear N E.field) V) :
    letI := (fieldData F E).topology
    letI := (fieldData F E).generalLinearTopologicalGroup N
    IsAdmissible ρ → Representation.IsIrreducible ρ →
      Nonempty (Representation.Equiv (ρ.comp (Shimura.KottwitzDual.twist N E.field))
        (smoothContragredient ρ)) := by
  intro hadm hirr
  obtain ⟨e⟩ := Langlands.Classification.TwoFactorCommutativity.gelfandKazhdan_inverseTranspose
    (E.asPadicField (p := p)) (fieldData F E) hN ρ hadm hirr
  let J := signedAntidiagonalUnit N E.field
  refine ⟨(Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom J⁻¹)) ?_).trans e⟩
  intro g
  change ρ J⁻¹ * ρ (J * transposeInv N E.field g * J⁻¹) =
    ρ (inverseTranspose N E.field g) * ρ J⁻¹
  rw [← map_mul, ← map_mul]
  congr 1
  change J⁻¹ * (J * transposeInv N E.field g * J⁻¹) = transposeInv N E.field g * J⁻¹
  group

namespace GeometricColumn
variable {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

private theorem representative_dual_character (b : IrreducibleBasis.{u,0} (weilSubgroup F E))
    (w : weilSubgroup F E) :
    (representative (dualBasisEquiv b)).representation.character w =
      (representative b).representation.character w⁻¹ := by
  have h : (dualBasisEquiv b).2.val =
      Quotient.mk _ (continuousIrreducibleDual (Quotient.out b.2.val)) := by
    change continuousIrreducibleDualClass b.2.val = _
    conv_lhs => rw [← Quotient.out_eq b.2.val]
    rfl
  obtain ⟨e⟩ := Quotient.exact ((Quotient.out_eq _).trans h)
  unfold representative
  rw [Representation.char_iso e]
  exact Representation.char_dual _ w

/-- The dual of a geometric representative represents the dual class. -/
def dual (B : GeometricColumn.{u,t} b) : GeometricColumn.{u,t} (dualBasisEquiv b) where
  X := FiniteRepresentation.dual B.X
  regular := ⟨(isContinuous_dual_iff B.X).mpr B.regular.1,
    (isIrreducible_dual_iff B.X).mpr B.regular.2⟩
  trace w := by
    rw [representative_dual_character, ← B.trace, map_inv]
    exact Representation.char_dual B.X.representation _

/-- The datum of the dual representative is the datum of the dual Weil class. -/
theorem datum_dual (B : GeometricColumn.{u,t} b) :
    B.dual.datum c₀ = cuspidalDatumOf _ c₀ (d := B.X.rank - 1)
      (continuousIrreducibleDualEquiv _ (irreducibleClassOf _ B.X B.regular)) := by
  have aux {d d' : ℕ} {a : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d.succPNat}
      {a' : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d'.succPNat}
      (he : d = d') (ha : a.val = a'.val) :
      cuspidalDatumOf _ c₀ a = cuspidalDatumOf _ c₀ a' := by
    subst d'
    rw [Subtype.ext ha]
  exact aux (congrArg (· - 1) (rank_dual B.X)) rfl

end GeometricColumn

namespace RowContext
variable (r : RowContext.{u,t,l} F E)
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- Without a quadratic lift the pinned twist matches each Weil column with its dual. -/
theorem matched_dual_of_lift_none (hl : r.lift = none)
    (h₀ : SupercuspidalDualCompatibility _ c₀) {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (B : GeometricColumn.{u,t} b) (C : GeometricColumn.{u,t} (dualBasisEquiv b)) :
    r.Matched (B.datum c₀) (C.datum c₀) := by
  let := (fieldData F E).topology
  have hσ : r.σ = 1 := r.trivial.mpr hl
  rw [C.datum_eq c₀ B.dual, B.datum_dual c₀]
  set d := B.X.rank - 1
  set σ := irreducibleClassOf _ B.X B.regular
  have hcls : cuspidalDatumOf _ c₀ (continuousIrreducibleDualEquiv _ σ) =
      ⟨d + 1, Nat.succ_pos d, supercuspidalDual _ (c₀ d.succPNat σ)⟩ := by
    unfold cuspidalDatumOf
    rw [(supercuspidalDualCompatibility_iff _ c₀).mp h₀]
  rw [hcls]
  refine ⟨rfl, ?_⟩
  let R := (B.datum c₀).representative
  let T : (fieldData F E).CuspidalDatum.{max u l,u} :=
    ⟨d + 1, Nat.succ_pos d, supercuspidalDual _ (c₀ d.succPNat σ)⟩
  change Nonempty (T.representative.obj.representation.Equiv
    (R.obj.representation.comp (glTwist r.σ (d + 1) r.square).toMonoidHom))
  let := (fieldData F E).generalLinearTopologicalGroup (d + 1)
  have hG : CompactOpenCofinal (GeneralLinear (d + 1) E.field) :=
    GeneralLinear.compactOpen_cofinal _ (fieldData F E) (d + 1)
  have hsc : GeneralLinear.SupercuspidalContragredientClosed.{u, max u l}
      (F := E.field) (n := d + 1) :=
    (fieldData F E).supercuspidalContragredientClosed
      GeneralLinear.supercuspidalContragredient (d + 1)
  have hR : R.isoClass = (B.datum c₀).cls := (B.datum c₀).isRepresentedBy_representative
  have hT : T.representative.isoClass = T.cls := T.isRepresentedBy_representative
  have h1 : GeneralLinear.SupercuspidalClass.contragredient hG hsc R.isoClass =
      T.representative.isoClass :=
    (congrArg (GeneralLinear.SupercuspidalClass.contragredient hG hsc) hR).trans hT.symm
  obtain ⟨e₁⟩ := (GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff
    hG hsc R T.representative).mp h1
  obtain ⟨e₂⟩ := twist_equiv_smoothContragredient (F := F) (E := E) (Nat.succ_pos d)
    R.obj.representation R.property.2.1 R.property.1
  have ht : (glTwist r.σ (d + 1) r.square).toMonoidHom =
      Shimura.KottwitzDual.twist (d + 1) E.field := by
    ext g : 1
    change Shimura.KottwitzDual.twist (d + 1) E.field (BaseChange.entrywiseAut r.σ (d + 1) g) = _
    rw [hσ, BaseChange.entrywiseAut_one_apply]
  rw [ht]
  exact ⟨e₁.symm.trans e₂.symm⟩

/-- The untwisted case of the matching of each Weil column with its dual column. -/
theorem matched_weilDual_of_lift_none (hl : r.lift = none)
    (h₀ : SupercuspidalDualCompatibility _ c₀) {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (B : GeometricColumn.{u,t} b) (C : GeometricColumn.{u,t} (r.weilDual b)) :
    r.Matched (B.datum c₀) (C.datum c₀) := by
  have hb : r.weilDual b = dualBasisEquiv b := by
    unfold weilDual
    rw [hl]
  revert C
  rw [hb]
  intro C
  exact r.matched_dual_of_lift_none c₀ hl h₀ B C

end RowContext
end Langlands.Endoscopy.CoTempered.MixedOperators
