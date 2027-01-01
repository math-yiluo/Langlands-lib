import Langlands.Geometry.Perverse.FourierWeightFields
import Langlands.Correspondence.Laumon.TameFourierReductionProof
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # A coordinate and a character for a closed puncture -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k L : Type u} [Field k] [Field L]

private lemma translatedLineMap (t : Spec (.of L) ⟶ affineLine k)
    (f : Spec (.of L) ⟶ Spec (.of k)) (h : t ≫ affineLine k ↘ Spec (.of k) = f) :
    ∃ e : affineLine L ⟶ affineLine k,
      IsPullback e (affineLine L ↘ Spec (.of L)) (affineLine k ↘ Spec (.of k)) f ∧
      affineLine.zero L ≫ e = t := by
  let a : PUnit.{u+1} → Γ(Spec (.of L), ⊤) := fun i ↦ t.appTop (AffineSpace.coord (Spec (.of k)) i)
  let s := AffineSpace.translation a
  let π := (affineLine L ↘ Spec (.of L))
  have : IsIso s := ⟨AffineSpace.translation (-a), by
    rw [show s = AffineSpace.translation a from rfl, ← AffineSpace.translation_add,
      add_neg_cancel, AffineSpace.translation_zero], by
    rw [show s = AffineSpace.translation a from rfl, ← AffineSpace.translation_add,
      neg_add_cancel, AffineSpace.translation_zero]⟩
  have hs : IsPullback s π π (𝟙 _) := IsPullback.of_horiz_isIso ⟨by
    rw [Category.comp_id]; exact AffineSpace.translation_over a⟩
  have sq := hs.paste_horiz (AffineSpace.isPullback_map f)
  rw [Category.id_comp] at sq
  refine ⟨_, sq, AffineSpace.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.w, ← Category.assoc, affineLine.zero_over, Category.id_comp, h]
  · intro i
    simp only [s, affineLine.zero, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord, AffineSpace.translation_appTop_coord, map_add,
      AffineSpace.zeroSection_appTop_coord, zero_add]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.zeroSection_over]
    rfl

/-- Move a chosen rational lift of `d` to the origin over its residue field. -/
lemma translatedPuncture [Finite k] (d : (affineLine k).finitePoints)
    (hd : 2 < Nat.card ((affineLine k).residueField d.1)) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (f : Spec (.of E) ⟶ Spec (.of k))
      (e : affineLine E ⟶ affineLine k), 2 < Nat.card E ∧ ringChar k = ringChar E ∧
      IsFinite f ∧ Etale f ∧ Surjective f ∧
      IsPullback e (affineLine E ↘ Spec (.of E)) (affineLine k ↘ Spec (.of k)) f ∧
      ∀ z, z ∉ Set.range (puncturedLineInclusion E) → e z = d.1 := by
  let E := (affineLine k).residueField d.1
  let : Finite E := d.2
  let : Fintype E := Fintype.ofFinite E
  let := ((affineLine k ↘ Spec (.of k)).residueFieldAlgebraMap d.1).toAlgebra
  have : Module.Finite k E := Module.Finite.of_finite
  let f : Spec (.of E) ⟶ Spec (.of k) := specOver E ↘ Spec (.of k)
  have hf : Etale f := by
    unfold f
    rw [specOver_over]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isReduced_of_perfectField k E))
  have hs : Surjective f := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ _⟩⟩
  obtain ⟨e, sq, he⟩ := translatedLineMap (L := E) ((affineLine k).fromSpecResidueField d.1) f
    ((affineLine k ↘ Spec (.of k)).specMap_residueFieldAlgebraMap d.1).symm
  refine ⟨E, inferInstance, inferInstance, f, e, hd, Algebra.ringChar_eq k E,
    inferInstanceAs (IsFinite (specOver E ↘ Spec (.of k))), hf, hs, sq, ?_⟩
  intro z hz
  have hm : z ∈ Set.range (affineLine.zero E).base := by
    rw [← (isCompl_range_affineLineZero_puncturedLineInclusion E).symm.compl_eq]
    exact hz
  obtain ⟨w, rfl⟩ := hm
  exact (congrArg (fun g : Spec (.of E) ⟶ affineLine k ↦ g w) he).trans
    ((affineLine k).fromSpecResidueField_apply d.1 w)

/-- A field with more than two elements admits a nontrivial Kummer character. -/
lemma existsKummerCharacter (E : Type u) [Field E] [Fintype E] (h : 2 < Nat.card E)
    (ℓ : ℕ) [Fact ℓ.Prime] : ∃ (n : ℕ) (_ : NeZero n) (ζ : E) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)),
      IsPrimitiveRoot ζ n ∧ χ ≠ 1 := by
  classical
  let n := Nat.card Eˣ
  have hn : 1 < n := by
    rw [Nat.card_eq_fintype_card] at h
    unfold n
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  refine ⟨n, ‹_›, ζ.val, AddChar.zmodChar n hω.pow_eq_one,
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hζ), ?_⟩
  apply (AddChar.zmod_char_ne_one_iff n _).mpr
  simpa using (show AddChar.zmodChar n hω.pow_eq_one (↑(1 : ℕ)) ≠ 1 by
    rw [AddChar.zmodChar_apply', pow_one]; exact hω.ne_one hn)

end Langlands.Geometry.Perverse.WeightAmplification
