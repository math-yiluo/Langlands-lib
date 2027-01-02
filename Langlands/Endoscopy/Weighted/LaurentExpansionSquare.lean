import Langlands.Endoscopy.Weighted.CompletedLaurentLoops

/-! # Integral and punctured spectra of a Laurent expansion -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open scoped ValuativeRel
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace Langlands.Endoscopy.Weighted.CompletedLoops

/-- An identification of two discs together with their generic points. -/
structure DiscSquare (A E B F : Type u) [CommRing A] [Field E] [CommRing B] [Field F]
    [Algebra A E] [Algebra B F] where
  disc : Spec (.of A) ≅ Spec (.of B)
  puncture : Spec (.of E) ≅ Spec (.of F)
  comm : Spec.algebraMap A E ≫ disc.hom = puncture.hom ≫ Spec.algebraMap B F

namespace DiscSquare
variable {A E B F C L : Type u} [CommRing A] [Field E] [CommRing B] [Field F]
  [CommRing C] [Field L] [Algebra A E] [Algebra B F] [Algebra C L]

/-- The comparison of punctures over the target disc. -/
def overPuncture (s : DiscSquare A E B F) :
    (Over.map s.disc.hom).obj (ringTest A E) ≅ ringTest B F :=
  Over.isoMk s.puncture s.comm.symm

/-- Compose disc comparisons, including their specified maps of punctures. -/
def trans (s : DiscSquare A E B F) (t : DiscSquare B F C L) : DiscSquare A E C L where
  disc := s.disc ≪≫ t.disc
  puncture := s.puncture ≪≫ t.puncture
  comm := by simp only [Iso.trans_hom, ← Category.assoc, s.comm]; rw [Category.assoc, t.comm,
    Category.assoc]
end DiscSquare

section
variable {L E : Type u} [Field L] [Field E] [ValuativeRel L] [ValuativeRel E]
  (e : L ≃+* E)
  (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))

private theorem inRing {F : Type u} [Field F] [ValuativeRel F] (z : F) :
    z ∈ Set.range (algebraMap ↥𝒪[F] F) ↔ z ∈ 𝒪[F] := by
  constructor
  · rintro ⟨a,rfl⟩; exact a.property
  · exact fun hz => ⟨⟨z,hz⟩,rfl⟩

/-- Restrict an isomorphism preserving the two integer rings. -/
def onIntegers : ↥𝒪[L] ≃+* ↥𝒪[E] where
  toFun x := ⟨e x, (inRing _).mp ((he x).mpr ⟨x,rfl⟩)⟩
  invFun y := ⟨e.symm y, (inRing _).mp ((he _).mp (by rw [e.apply_symm_apply]; exact ⟨y,rfl⟩))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (e.map_add _ _)
  map_mul' x y := Subtype.ext (e.map_mul _ _)

/-- An integral field isomorphism gives a commutative square of spectra. -/
def integerSquare : DiscSquare ↥𝒪[E] E ↥𝒪[L] L where
  disc := Scheme.Spec.mapIso (onIntegers e he).toCommRingCatIso.op
  puncture := Scheme.Spec.mapIso e.toCommRingCatIso.op
  comm := by
    change Spec.algebraMap ↥𝒪[E] E ≫ Spec.map (onIntegers e he).toCommRingCatIso.hom =
      Spec.map e.toCommRingCatIso.hom ≫ _
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
    rfl
end

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (Ω : Type u) [Field Ω]

/-- Identify the power series disc with the Laurent integer disc. -/
def seriesSquare : DiscSquare (PowerSeries Ω) (LaurentSeries Ω) ↥𝒪[LaurentSeries Ω]
    (LaurentSeries Ω) where
  disc := laurentDiscIso Ω
  puncture := Iso.refl _
  comm := by
    rw [Iso.refl_hom, Category.id_comp]
    let i := LocalField.Laurent.powerSeriesEquivIntegers Ω
    change _ ≫ Spec.map i.toCommRingCatIso.inv = _
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x : 2
    obtain ⟨y,rfl⟩ := i.surjective x
    change algebraMap (PowerSeries Ω) (LaurentSeries Ω) (i.symm (i y)) =
      algebraMap ↥𝒪[LaurentSeries Ω] (LaurentSeries Ω) (i y)
    rw [i.symm_apply_apply]
    rfl

variable {L : Type u} [Field L] [ValuativeRel L] (e : L ≃+* LaurentSeries Ω)
  (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[LaurentSeries Ω] (LaurentSeries Ω)) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L))

/-- Compare a power series disc with the integer disc of a field admitting
an integral Laurent expansion. -/
def expansionSquare : DiscSquare (PowerSeries Ω) (LaurentSeries Ω) ↥𝒪[L] L :=
  (seriesSquare Ω).trans (integerSquare e he)

theorem expansionSquare_puncture : (expansionSquare Ω e he).puncture.hom =
    Spec.map e.toCommRingCatIso.hom := Category.id_comp _

end Langlands.Endoscopy.Weighted.CompletedLoops
