import Langlands.Endoscopy.CoTempered.MixedArtinBlock
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Weil.Representation.ContinuousIrreducibleCarrierEquiv
import Langlands.Weil.Representation.IrreducibleCharacter
import Langlands.Correspondence.AssemblyMultisegments

/-! # Geometric local representatives of infinitesimal Weil classes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence AssemblyWellDefined PadicField.TopologicalData
universe u t l v w
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- A geometric Weil representation giving the indicated infinitesimal class
in the Artin convention on the common closure. -/
structure GeometricColumn (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) where
  X : LocalWeilRepresentation.{u,t} (E.asPadicField (p := p))
  regular : X.IsContinuous ∧ X.IsIrreducible
  trace : ∀ w, X.representation.character ((standaloneWeilEquiv F E).symm w)⁻¹ =
    (representative b).representation.character w

namespace GeometricColumn
variable {b b' : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (B : GeometricColumn.{u,t} b) (C : GeometricColumn.{u,t} b')
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- The cuspidal class of the geometric representative. -/
def datum : (fieldData F E).CuspidalDatum.{max u l,u} :=
  cuspidalDatumOf _ c₀ (d := B.X.rank - 1) (irreducibleClassOf _ B.X B.regular)

section Change
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H]
    (s : G ≃ₜ* H) (V : FiniteRepresentation.{0,u,v} ℂ H)

private def changeDual : FiniteRepresentation.{0,u,w} ℂ G :=
  transport (restrict (s : G →ₜ* H).toMonoidHom (dual V))

private theorem changeDual_regular (h : V.IsContinuous ∧ V.IsIrreducible) :
    (changeDual.{u,v,w} s V).IsContinuous ∧ (changeDual.{u,v,w} s V).IsIrreducible := by
  let W := restrict (s : G →ₜ* H).toMonoidHom (dual V)
  let e := coordinatesEquiv.{u,v,w} W
  refine ⟨(isContinuous_iff_of_equiv e).mpr ?_,
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr ?_⟩
  · exact isContinuous_restrict _ s.continuous ((isContinuous_dual_iff V).mpr h.1)
  · exact (isIrreducible_restrict_iff _ s.surjective _).mpr ((isIrreducible_dual_iff V).mpr h.2)

omit [IsTopologicalGroup H] in
private theorem changeDual_trace (g : G) :
    (changeDual.{u,v,w} s V).representation.character g = V.representation.character (s g)⁻¹ := by
  unfold changeDual
  rw [Representation.char_iso (coordinatesEquiv _)]
  exact Representation.char_dual V.representation (s g)

end Change

/-- Move a Weil basis element into the carrier universe of the correspondence. -/
def ofBasis (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) : GeometricColumn.{u,t} b where
  X := changeDual (standaloneWeilEquiv F E) (representative b)
  regular := changeDual_regular _ _ b.2.val.out.property
  trace w := by rw [changeDual_trace,map_inv,ContinuousMulEquiv.apply_symm_apply,inv_inv]

variable (Y : LocalWeilRepresentation.{u,t} (E.asPadicField (p := p)))
    (hY : Y.IsContinuous ∧ Y.IsIrreducible)

/-- Conversely, a geometric local irreducible determines a class in carrier universe zero. -/
def key : IrreducibleBasis.{u,0} (weilSubgroup F E) :=
  let h := changeDual_regular.{u,t,0} (standaloneWeilEquiv F E).symm Y hY
  basisOf ⟨_,h.1⟩ h.2

def ofLocal : GeometricColumn.{u,t} (key (F := F) (E := E) Y hY) where
  X := Y
  regular := hY
  trace w := by
    have h := changeDual_regular.{u,t,0} (standaloneWeilEquiv F E).symm Y hY
    obtain ⟨e⟩ := (basisOf_eq_iff ⟨_,h.1⟩ h.2 (key (F := F) (E := E) Y hY)).mp rfl
    rw [← Representation.char_iso e,changeDual_trace]

private theorem equiv_of_character {G : Type u} [Group G]
    (V W : FiniteRepresentation.{0,u,v} ℂ G) (hV : V.IsIrreducible)
    (h : V.representation.character = W.representation.character) :
    Nonempty (FiniteRepresentation.Equiv V W) := by
  apply irreducibleCharacterComparison V W hV _ h
  have he := congrFun h 1
  rw [Representation.char_one,Representation.char_one] at he
  exact Nat.cast_injective (R := ℂ) he

/-- The datum is independent of the local model. -/
theorem datum_eq (B' : GeometricColumn.{u,t} b) : B.datum c₀ = B'.datum c₀ := by
  have h : B.X.representation.character = B'.X.representation.character := by
    funext w
    have hw := (B.trace (standaloneWeilEquiv F E w⁻¹)).trans
      (B'.trace (standaloneWeilEquiv F E w⁻¹)).symm
    simpa only [ContinuousMulEquiv.symm_apply_apply,inv_inv] using hw
  obtain ⟨e⟩ := equiv_of_character B.X B'.X B.regular.2 h
  have hd := rank_eq_of_equiv e
  have aux {d d' : ℕ} {a : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d.succPNat}
      {a' : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d'.succPNat}
      (he : d = d') (ha : a.val = a'.val) :
      cuspidalDatumOf _ c₀ a = cuspidalDatumOf _ c₀ a' := by
    subst d'
    rw [Subtype.ext ha]
  exact aux (congrArg (· - 1) hd) (Quotient.sound ⟨e⟩)

/-- Rankwise injectivity of the correspondence distinguishes the Weil labels. -/
theorem faithful (h₀ : IsSupercuspidalCorrespondence _ c₀) (he : B.datum c₀ = C.datum c₀) :
    b = b' := by
  have hs := congrArg (fieldData F E).singletonSegment he
  have h := (segmentOf_injective _ (c0 := c₀) (fun n => (h₀.1 n).1)
    (σ := irreducibleClassOf _ B.X B.regular) (σ' := irreducibleClassOf _ C.X C.regular)
    (m := 0) (m' := 0) hs).1
  obtain ⟨e⟩ := (classOf_eq_iff B.X C.X).mp (weilClassForget_congr _ h)
  have hχ : (representative b).representation.character =
      (representative b').representation.character := by
    funext g
    rw [← B.trace,← C.trace,Representation.char_iso e]
  apply basis_ext
  rw [← Quotient.out_eq b.2.val,← Quotient.out_eq b'.2.val]
  exact Quotient.sound (equiv_of_character _ _ b.2.val.out.property.2 hχ)

end GeometricColumn
end Langlands.Endoscopy.CoTempered.MixedOperators
