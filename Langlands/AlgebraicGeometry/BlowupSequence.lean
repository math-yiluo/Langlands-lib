import WeilConjectures.Blowup.BlowupUniversal
import WeilConjectures.Blowup.Principalization
import WeilConjectures.Blowup.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Finite blow-up sequences -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The morphism is isomorphic over the target to the blow-up of the given ideal sheaf. -/
def IsBlowupOf (π : Y ⟶ X) (I : X.IdealSheafData) : Prop :=
  ∃ e : Y ≅ I.blowup, e.hom ≫ I.blowupMap = π

/-- The universal property characterizes the blow-up independently of its construction. -/
theorem isBlowupOf_iff (π : Y ⟶ X) (I : X.IdealSheafData) :
    IsBlowupOf π I ↔
      (I.comap π).IsInvertible ∧
        ∀ {T : Scheme.{u}} (t : T ⟶ X), (I.comap t).IsInvertible →
          ∃! q : T ⟶ Y, q ≫ π = t := by
  constructor
  · rintro ⟨e, rfl⟩
    constructor
    · rw [Scheme.IdealSheafData.comap_comp]
      exact I.isInvertible_comap_blowupMap.comap_of_isOpenImmersion e.hom
    · intro T t ht
      obtain ⟨l, hl⟩ := I.exists_lift_blowup ht
      refine ⟨l ≫ e.inv, by simpa using hl, fun q hq ↦ ?_⟩
      rw [← cancel_mono e.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact I.hom_ext_of_isInvertible_comap ht (by simpa only [Category.assoc] using hq) hl
  · rintro ⟨hπ, lift⟩
    obtain ⟨l, hl⟩ := I.exists_lift_blowup hπ
    obtain ⟨r, hr, -⟩ := lift I.blowupMap I.isInvertible_comap_blowupMap
    refine ⟨⟨l, r, ?_, ?_⟩, hl⟩
    · obtain ⟨q, hq, hUniq⟩ := lift π hπ
      exact (hUniq (l ≫ r) (by simp [Category.assoc, hr, hl])).trans
        (hUniq (𝟙 Y) (Category.id_comp π)).symm
    · exact I.hom_ext_of_isInvertible_comap I.isInvertible_comap_blowupMap
        (by simp [Category.assoc, hl, hr]) (Category.id_comp I.blowupMap)

/-- A blow-up along a quasi-coherent ideal of a locally Noetherian scheme is proper. -/
theorem IsBlowupOf.isProper {π : Y ⟶ X} {I : X.IdealSheafData}
    [IsLocallyNoetherian X] (h : IsBlowupOf π I) : IsProper π := by
  obtain ⟨e, rfl⟩ := h
  infer_instance

/-- A finite sequence of blow-ups from the original scheme to the final scheme. -/
inductive BlowupSequence (X : Scheme.{u}) : Scheme.{u} → Type (u + 1)
  | nil : BlowupSequence X X
  | snoc {Y Z : Scheme.{u}} (previous : BlowupSequence X Y) (center : Y.IdealSheafData)
      (step : Z ⟶ Y) (isBlowup : IsBlowupOf step center) : BlowupSequence X Z

namespace BlowupSequence

/-- The composite from the final scheme to the original scheme. -/
def hom : {Y : Scheme.{u}} → BlowupSequence X Y → (Y ⟶ X)
  | _, .nil => 𝟙 X
  | _, .snoc previous _ step _ => step ≫ previous.hom

/-- Every center of the sequence is smooth over the given base. -/
def HasSmoothCenters {S : Scheme.{u}} (f : X ⟶ S) :
    {Y : Scheme.{u}} → BlowupSequence X Y → Prop
  | _, .nil => True
  | _, .snoc previous I _ _ =>
    previous.HasSmoothCenters f ∧ Smooth (I.subschemeι ≫ previous.hom ≫ f)

/-- The composite of a blow-up sequence over a locally Noetherian scheme is proper. -/
theorem isProper [IsLocallyNoetherian X] (seq : BlowupSequence X Y) : IsProper seq.hom := by
  induction seq with
  | nil =>
    change IsProper (𝟙 X)
    infer_instance
  | snoc previous I step hstep ih =>
    have : LocallyOfFiniteType previous.hom := ih.toLocallyOfFiniteType
    have : IsLocallyNoetherian _ := LocallyOfFiniteType.isLocallyNoetherian previous.hom
    have : IsProper step := hstep.isProper
    change IsProper (step ≫ previous.hom)
    infer_instance

end BlowupSequence

end Langlands.AlgebraicGeometry
