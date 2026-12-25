import Langlands.GroupScheme.Loop.SpringerOpen
import Langlands.GroupScheme.Loop.SpringerCriterionProof
import Langlands.Ngo.Hitchin.Regular
import Langlands.Ngo.TwistedRegularGerbeProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersionExtendScalars
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Detecting regularity along the closed section of the disc -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands

/-- Restriction along a finite field extension preserves the affine open criterion. -/
theorem IsOpenImmersionOnAffines.extendScalars {k K : Type u} [Field k] [Field K]
    [Algebra k K] [Module.Finite k K] {F F' : CommAlgCat.{u} (CommRingCat.of K) ⥤ Type v}
    {α : F' ⟶ F} (h : IsOpenImmersionOnAffines α) :
    IsOpenImmersionOnAffines (Functor.whiskerLeft (CommAlgCat.extendScalars (CommRingCat.of k) K) α) := by
  refine ⟨fun A => h.1 _, fun A x => ?_⟩
  obtain ⟨s, hs⟩ := h.2 _ x
  exact ⟨{a | (1 : K) ⊗ₜ[k] a ∈ Ideal.span s}, fun B f =>
    (hs _ _).trans (AffineImmersionExtendScalars.span_image_map_eq_top_iff s f.hom)⟩

namespace GroupScheme.Loop

open FppfTorsor Ngo.Hitchin
variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

private theorem span_constantCoeff (s : Set (PowerSeries B)) :
    Ideal.span s = ⊤ ↔ Ideal.span (PowerSeries.constantCoeff '' s) = ⊤ := by
  rw [← Ideal.map_span]
  constructor
  · intro h
    rw [h, Ideal.map_top]
  · intro h
    obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).mp
      (show (1 : B) ∈ (Ideal.span s).map PowerSeries.constantCoeff by rw [h]; trivial)
    exact Ideal.eq_top_of_isUnit_mem _ hx (PowerSeries.isUnit_iff_constantCoeff.mpr
      (he.symm ▸ isUnit_one))

/-- Containment of a whole disc in a given open is an open condition on the test. -/
theorem discOpen (W : (discSpec A).left.Opens) : ∃ s : Set A,
    ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B), Set.range (discSpecMap f).left ⊆ (W : Set _) ↔
      Ideal.span (f.hom '' s) = ⊤ := by
  have hc : IsClosed ((W : Set (discSpec A).left)ᶜ : Set (PrimeSpectrum (PowerSeries A))) :=
    W.isOpen.isClosed_compl
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hc
  have hw : (W : Set (discSpec A).left) = (PrimeSpectrum.zeroLocus s)ᶜ := by
    erw [← hs, compl_compl]
  refine ⟨PowerSeries.constantCoeff '' s, fun B f => ?_⟩
  let φ := PowerSeries.map f.hom.toRingHom
  have he : f.hom '' (PowerSeries.constantCoeff '' s) =
      PowerSeries.constantCoeff '' (φ '' s) := by
    rw [Set.image_image, Set.image_image]
    congr 1
  change Set.range (PrimeSpectrum.comap φ) ⊆ _ ↔ _
  rw [hw, he, ← span_constantCoeff, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
    PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.preimage_comap_zeroLocus,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x => h ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩

namespace SpringerDatum
variable (D : SpringerDatum G) (x : Framed G A)

private theorem exists_regularOpen (h : HiggsPair.StableOpen G D.regular (V := D.V))
    (s : D.Sections x) : ∃ W : (discSpec A).left.Opens,
    ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      (s.map f).LiesIn D.regular ↔ Set.range (discSpecMap f).left ⊆ (W : Set _) := by
  let := TwistBaseChange.action (discSpec A).hom G D.V
  let P : HiggsPair (discGroup G A) ((Over.pullback (discSpec A).hom).obj D.V) := ⟨x.P, s.val⟩
  let U : ((Over.pullback (discSpec A).hom).obj D.V).left.Opens :=
    pullback.fst D.V.hom (discSpec A).hom ⁻¹ᵁ D.regular
  have hU := HiggsPair.StableOpen.pullback D.regular h (discSpec A).hom
  refine ⟨P.fieldOpen U, fun B f => ?_⟩
  have test (p : (x.map f).P.X.left) : SectionMap.projection (s.map f).val p ∈ D.regular ↔
      (discSpecMap f).left ((x.map f).P.X.hom p) ∈ P.fieldOpen U := by
    let q := pullback.fst x.P.X.hom (discSpecMap f).left p
    have eq : (discSpecMap f).left ((x.map f).P.X.hom p) = P.bundle.X.hom q :=
      congrArg (fun g : pullback x.P.X.hom (discSpecMap f).left ⟶ (discSpec A).left => g p)
        (pullback.condition (f := x.P.X.hom) (g := (discSpecMap f).left)).symm
    rw [eq]
    refine Iff.trans ?_ (HiggsPair.mem_fieldOpen_iff U hU P q).symm
    change SectionMap.projection (SectionMap.pull s.val (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f))) p ∈ D.regular ↔ _
    rw [SectionMap.projection_pull]
    rfl
  constructor
  · rintro hs _ ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := (x.map f).P.X.hom.surjective y
    exact (test p).mp (hs p)
  · exact fun hr p => (test p).mpr (hr ⟨_, rfl⟩)

private theorem range_regularInclusion (z : D.fibre.toFunctor.obj A) :
    z ∈ Set.range (D.regularInclusion.app A) ↔ z.val ∈ D.regularPart.obj A := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · exact fun h => ⟨⟨z.val, h⟩, rfl⟩

/-- Separatedness identifies every extension after base change with the pulled-back one. -/
theorem regular_open [IsSeparated D.V.hom] (h : HiggsPair.StableOpen G D.regular (V := D.V)) :
    IsOpenImmersionOnAffines D.regularInclusion := by
  refine ⟨fun A _ _ e => Subtype.ext (congrArg (fun z : D.fibre.toFunctor.obj A => z.val) e), ?_⟩
  rintro A ⟨_, x, s, rfl, _⟩
  obtain ⟨W, hW⟩ := D.exists_regularOpen x h s
  obtain ⟨t, ht⟩ := discOpen W
  refine ⟨t, fun B f => ?_⟩
  rw [D.range_regularInclusion, ← ht B f, ← hW B f]
  change Quotient.mk _ (x.map f) ∈ (D.locus D.regular).obj B ↔ _
  rw [D.mem_locus_iff]
  have := sectionUniqueness D (x.map f)
  exact ⟨fun ⟨s', hs'⟩ => Subsingleton.elim s' (s.map f) ▸ hs', fun hs => ⟨_, hs⟩⟩

end SpringerDatum

theorem springerOpen : SpringerOpenStatement.{u} := by
  refine ⟨fun D _ h => D.regular_open h, ?_⟩
  intro k K _ _ _ _ S G V C _ b ε U h r a
  let := b
  have hU : HiggsPair.StableOpen G (V := V) U := h.invariant
  let D := SpringerDatum.specialize (k := CommRingCat.of K) b r (a ≫ ε) U
  have : IsSeparated D.V.hom := by change IsSeparated (pullback.snd V.hom r); infer_instance
  exact IsOpenImmersionOnAffines.extendScalars (k := k) (K := K)
    (D.regular_open (HiggsPair.StableOpen.pullback U hU r))

end GroupScheme.Loop
end Langlands
