import Langlands.Geometry.Perverse.MiddleDuality
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.OpenRestrictionProof
import Langlands.Geometry.Perverse.LisseVerdierDualProof
import Langlands.Geometry.Perverse.DualizingVanishingProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof
import WeilConjectures.PoincareDuality.ProjectionFormula

/-! # Characterizing the perverse support bound by tensor pairings -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open DerivedCategory.TStructure AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Detect an ordinary upper bound by successively testing the last possible
cohomology sheaf. -/
private lemma lisseUpper {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    (K : Db ℓ Y) (hl : LisseCohomology ℓ K) (m : ℤ)
    (h : ∀ (q : ℤ), m < q → ∀ M : Modules ℓ Y, ProEtale.IsLocallyFree (coeff ℓ Y) M →
      ∀ f : K.obj ⟶ (DerivedCategory.singleFunctor _ q).obj M, f = 0) : K.obj.IsLE m := by
  let P : ObjectProperty (Modules ℓ Y) := ProEtale.IsLocallyFree (coeff ℓ Y)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  have : P.ContainsZero := ⟨0, isZero_zero _,
    isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ Y
      (ProEtale.isLocallyFinitelyPresented_of_isZero _ (isZero_zero _))⟩
  have hK : DerivedCategory.homologyProperty P K.obj := hl
  suffices ∀ r : ℕ, t.IsLE K.obj (m + r) → t.IsLE K.obj m by
    obtain ⟨b, hb⟩ := K.property.1.2
    exact this (b - m).toNat (t.isLE_of_le _ b _ (by omega))
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hb
    let b : ℤ := m + r + 1
    have : t.IsLE K.obj b := t.isLE_of_le K.obj (m + (r + 1 : ℕ)) _ (by omega)
    apply ih
    apply (t.isLE_iff_isZero_truncGE_obj _ b rfl K.obj).mpr
    let T := (t.truncGE b).obj K.obj
    have : T.IsLE b := inferInstanceAs (t.IsLE ((t.truncGE b).obj K.obj) b)
    have : T.IsGE b := inferInstanceAs (t.IsGE ((t.truncGE b).obj K.obj) b)
    obtain ⟨M, ⟨e⟩⟩ := T.exists_iso_singleFunctor_obj_of_isGE_of_isLE b
    have hM := P.prop_of_iso ((DerivedCategory.homologyFunctor _ b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ b).app M)
      (DerivedCategory.homologyProperty_truncGE hK b b)
    rw [IsZero.iff_id_eq_zero]
    apply t.from_truncGE_obj_ext
    rw [comp_zero, Category.comp_id, ← cancel_mono e.hom, zero_comp]
    exact h b (by omega) M hM _

variable {F : Type u} [Field F] [Fact (ringChar F).Prime] [Fact (ringChar F ≠ ℓ)]
  {X Y : Over (Spec (.of F))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1600000 in
private lemma smoothUpper (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (K : Db ℓ X.left) (hl : LisseCohomology ℓ K) (n : ℤ) (ht : DualizingTest ℓ X n K) :
    le ℓ X.left n K := by
  have hd := topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom d
  apply le_of_ordinary ℓ K n d hd
  apply lisseUpper ℓ K hl
  intro q hq M hM f
  let B := lisseSingle ℓ M hM
  let D := verdierDual ℓ (X := X) B
  obtain ⟨⟨N, ⟨e⟩⟩, he⟩ := lisseVerdierDual F ℓ X d M hM
  have hD : D.obj.IsLE (-(2 * d : ℤ)) := t.isLE_of_iso e.symm _
  have hD' := le_of_ordinary ℓ D (-(d : ℤ)) d hd (by
    rw [show -(d : ℤ) - d = -(2 * d : ℤ) by omega]
    exact hD)
  have ha := le_shift ℓ X.left _ q (-n - 1) rfl D
    (le_mono ℓ X.left (by omega : -(d : ℤ) ≤ q + (-n - 1)) D hD')
  let a := DerivedCategory.commShiftTensorLeft (Modules ℓ X.left) D.obj
  let b := DerivedCategory.commShiftTensorRight (Modules ℓ X.left) K.obj
  let s := ((ProEtale.boundedConstructible (coeff ℓ X.left)).ι.commShiftIso q).app K
  let sD := ((ProEtale.boundedConstructible (coeff ℓ X.left)).ι.commShiftIso q).app D
  let E : D ⊗ (K⟦q⟧) ≅ (D⟦q⟧) ⊗ K := ObjectProperty.isoMk _
    (tensorIso (Iso.refl D.obj) s ≪≫
      (@Functor.commShiftIso _ _ _ _ _ _ _ _ _ a q).app K.obj ≪≫
      ((@Functor.commShiftIso _ _ _ _ _ _ _ _ _ b q).app D.obj).symm ≪≫
      tensorIso sD.symm (Iso.refl K.obj))
  obtain ⟨φ⟩ := he (K⟦q⟧)
  have hz : ∀ g : K⟦q⟧ ⟶ B, g = 0 := by
    intro g
    apply φ.injective
    rw [← cancel_epi E.inv]
    exact (ht _ ha _).trans (ht _ ha _).symm
  let s' := ((DerivedCategory.singleFunctors (Modules ℓ X.left)).shiftIso q 0 q (by omega)).app M
  apply (shiftFunctor _ q).map_eq_zero_iff.mp
  rw [← cancel_epi s.hom, comp_zero, ← cancel_mono s'.hom, zero_comp]
  exact congrArg (fun u : K⟦q⟧ ⟶ B ↦ u.hom) (hz (ObjectProperty.homMk _))

set_option maxHeartbeats 1200000 in
private lemma restrictTest (j : Y ⟶ X) (n : ℤ) (K : Db ℓ X.left)
    (ht : DualizingTest ℓ X n K)
    (h : ∀ A, le ℓ Y.left (-n - 1) A → le ℓ X.left (-n - 1)
      ((boundedConstructibleLowerShriek ℓ j).obj A)) :
    DualizingTest ℓ Y n ((pull ℓ j.left).obj K) := by
  intro A hA f
  let e := asIso (boundedConstructibleExceptionalProjectionMorphism ℓ j A K)
  let E := (Iso.homCongr e (Iso.refl (dualizingComplex ℓ X))).trans
    (((boundedConstructibleUpperShriekAdjunction ℓ j).homEquiv _ (dualizingComplex ℓ X)).trans
      (Iso.homCongr (Iso.refl _) (upperShriekDualizingComplexIso ℓ j)))
  apply E.symm.injective
  exact (ht _ (h _ hA) _).trans (ht _ (h _ hA) _).symm

set_option maxHeartbeats 1200000 in
private lemma closedRestrictTest (i : Y ⟶ X) [IsClosedImmersion i.left] (n : ℤ)
    (K : Db ℓ X.left) (ht : DualizingTest ℓ X n K) :
    DualizingTest ℓ Y n ((pull ℓ i.left).obj K) := by
  apply restrictTest ℓ i n K ht
  intro A hA
  let r : PushStable ℓ i.left := boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne ℓ i
  exact (le ℓ X.left _).prop_of_iso ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ i).app
    A).symm (le_push_closed ℓ i.left r X.hom A _ hA)

set_option maxHeartbeats 1200000 in
private lemma openRestrictTest (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left] (n : ℤ)
    (K : Db ℓ X.left) (ht : DualizingTest ℓ X n K) :
    DualizingTest ℓ Y n ((pull ℓ j.left).obj K) := by
  apply restrictTest ℓ j n K ht
  intro A hA
  exact (le ℓ X.left _).prop_of_iso ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek
    ℓ j).app A).symm (le_extendByZero ℓ j.left (openExtensionStable ℓ j.left) X.hom A _ hA)

set_option maxHeartbeats 1200000 in
private lemma shriekPairing (j : Y ⟶ X) [IsImmersion j.left] (n : ℤ) (K A : Db ℓ X.left)
    (ht : DualizingTest ℓ Y n ((pull ℓ j.left).obj K)) (hA : le ℓ X.left (-n - 1) A)
    (f : (boundedConstructibleLowerShriek ℓ j).obj ((pull ℓ j.left).obj (A ⊗ K)) ⟶
      dualizingComplex ℓ X) : f = 0 := by
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j
  let E := ((boundedConstructibleUpperShriekAdjunction ℓ j).homEquiv (P.obj (A ⊗ K))
    (dualizingComplex ℓ X)).trans (Iso.homCongr (Functor.Monoidal.μIso P A K).symm
      (upperShriekDualizingComplexIso ℓ j))
  have h := ht _ (le_pull ℓ j.left A _ hA)
  exact E.injective ((h (E f)).trans (h (E 0)).symm)

set_option maxHeartbeats 1200000 in
private lemma closedPairing (i : Y ⟶ X) [IsClosedImmersion i.left] (n : ℤ) (K A : Db ℓ X.left)
    (ht : DualizingTest ℓ Y n ((pull ℓ i.left).obj K)) (hA : le ℓ X.left (-n - 1) A)
    (f : (boundedConstructibleLowerStar ℓ i).obj ((pull ℓ i.left).obj (A ⊗ K)) ⟶
      dualizingComplex ℓ X) : f = 0 := by
  let e := (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ i).app
    ((pull ℓ i.left).obj (A ⊗ K))
  rw [← cancel_epi e.hom, comp_zero]
  exact shriekPairing ℓ i n K A ht hA _

set_option maxHeartbeats 1600000 in
private lemma testReduction (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℤ)
    (h : ∀ K, le ℓ (overReduction X).left n K ↔ DualizingTest ℓ (overReduction X) n K)
    (K : Db ℓ X.left) : le ℓ X.left n K ↔ DualizingTest ℓ X n K := by
  let r := overReductionι X
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ r
  constructor
  · intro hK A hA f
    let e := asIso ((boundedConstructibleUpperStarLowerStarAdjunction ℓ r).unit.app (A ⊗ K))
    rw [← cancel_epi e.inv, comp_zero]
    exact closedPairing ℓ r n K A ((h _).mp (le_pull ℓ r.left K n hK)) hA _
  · intro ht
    let e := asIso ((boundedConstructibleUpperStarLowerStarAdjunction ℓ r).unit.app K)
    let p : PushStable ℓ r.left := boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne ℓ r
    exact (le ℓ X.left n).prop_of_iso e.symm (le_push_closed ℓ r.left p X.hom _ n
      ((h _).mpr (closedRestrictTest ℓ r n K ht)))

variable [PerfectField F]

set_option maxHeartbeats 1200000 in
private lemma smoothPairing (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [IrreducibleSpace X.left] (e : ℕ) [SmoothOfRelativeDimension e X.hom]
    (n : ℤ) (K : Db ℓ X.left) (hl : LisseCohomology ℓ K) (hK : le ℓ X.left n K) :
    DualizingTest ℓ X n K := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom e
  have hb := (lisseSupportBound F ℓ X e hd K hl n).mp hK
  intro A hA f
  rw [← cancel_epi (β_ K A).hom, comp_zero]
  exact dualizingVanishing F ℓ X e hd.le (n - e) (-n - 1) (by omega) K A hb hA _

set_option maxHeartbeats 1600000 in
private lemma testOpen (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    [IrreducibleSpace Y.left] (e : ℕ) [SmoothOfRelativeDimension e Y.hom]
    (n : ℤ) (h : ∀ K, le ℓ (overClosedComplementObj j).left n K ↔
      DualizingTest ℓ (overClosedComplementObj j) n K)
    (K : Db ℓ X.left) (hl : LisseCohomology ℓ ((pull ℓ j.left).obj K)) :
    le ℓ X.left n K ↔ DualizingTest ℓ X n K := by
  let i := overClosedComplement j
  have hc : IsCompl (Set.range j.left.base) (Set.range i.left.base) :=
    (isCompl_range_overClosedComplement j).symm
  constructor
  · intro hK A hA f
    obtain ⟨δ, hT⟩ := exists_distTriang_openClosed_boundedConstructible ℓ
      (j := j) (i := i) hc (A ⊗ K)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f
      (shriekPairing ℓ j n K A (smoothPairing ℓ Y e n _ hl (le_pull ℓ j.left K n hK)) hA _)
    have hg' : g = 0 := closedPairing ℓ i n K A ((h _).mp (le_pull ℓ i.left K n hK)) hA g
    rw [hg, hg', comp_zero]
  · intro ht
    have cover : ∀ x : X.left, x ∈ Set.range j.left.base ∨ x ∈ Set.range i.left.base := by
      intro x
      change x ∈ Set.range j.left.base ⊔ Set.range i.left.base
      rw [hc.sup_eq_top]
      trivial
    exact (le_iff_of_cover ℓ j.left X.hom i.left cover K n).mpr
      ⟨smoothUpper ℓ Y e _ hl n (openRestrictTest ℓ j n K ht),
        (h _).mpr (closedRestrictTest ℓ i n K ht)⟩

set_option maxHeartbeats 1600000 in
private lemma testInduction (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (C : TopologicalSpace.Closeds X.left) :
    ∀ (Z : Over (Spec (.of F))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (g : Z ⟶ X) [IsClosedImmersion g.left],
      Set.range g.left.base ⊆ C → ∀ K, le ℓ Z.left n K ↔ DualizingTest ℓ Z n K := by
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  suffices H : ∀ (Z : Over (Spec (.of F))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] [AlgebraicGeometry.IsReduced Z.left] (g : Z ⟶ X)
      [IsClosedImmersion g.left], Set.range g.left.base ⊆ C →
      ∀ K, le ℓ Z.left n K ↔ DualizingTest ℓ Z n K by
    intro Z _ _ _ g _ hg
    let r := overReductionι Z
    have : IsClosedImmersion (r ≫ g).left := by rw [Over.comp_left]; infer_instance
    exact testReduction ℓ Z n
      (H _ (r ≫ g) fun y ⟨z, hz⟩ ↦ hg ⟨r.left.base z, by simpa using hz⟩)
  intro Z _ _ _ _ g _ hg K
  rcases isEmpty_or_nonempty Z.left with hZ | hZ
  · exact ⟨fun _ A _ _ ↦ (isZero_boundedConstructible_of_isEmpty ℓ (Z := Z) (A ⊗ K)).eq_of_src _ _,
      fun _ x ↦ isEmptyElim x⟩
  obtain ⟨U, e, _, hi, he, hl⟩ := genericLissity F ℓ Z.left Z.hom K
  let j := overRestrictι Z U
  let i := overClosedComplement j
  have : IrreducibleSpace (overRestrict Z U).left := hi
  have : SmoothOfRelativeDimension e (overRestrict Z U).hom := he
  have : IsClosedImmersion (i ≫ g).left := by rw [Over.comp_left]; infer_instance
  have hlt : (⟨Set.range (i ≫ g).left.base, (i ≫ g).left.isClosedEmbedding.isClosed_range⟩ :
      TopologicalSpace.Closeds X.left) < C := by
    refine lt_of_le_of_ne (fun y ⟨z, hz⟩ ↦ hg ⟨i.left.base z, by simpa using hz⟩) fun h ↦ ?_
    obtain ⟨u⟩ := (inferInstance : Nonempty (overRestrict Z U).left)
    have hy : g.left.base (j.left.base u) ∈ (C : Set X.left) := hg ⟨_, rfl⟩
    rw [← h] at hy
    obtain ⟨z, hz⟩ := hy
    have hz' : i.left.base z = j.left.base u :=
      g.left.isClosedEmbedding.injective (by simpa using hz)
    exact Set.disjoint_left.1 (isCompl_range_overClosedComplement j).disjoint ⟨z, hz'⟩ ⟨u, rfl⟩
  exact testOpen ℓ j e n (ih _ hlt _ (i ≫ g) subset_rfl) K hl

set_option maxHeartbeats 1200000 in
omit [PerfectField F] in
private lemma testDual (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (K : Db ℓ X.left) :
    DualizingTest ℓ X n K ↔ ge ℓ X.left (-n) (verdierDual ℓ (X := X) K) := by
  let E := fun A : Db ℓ X.left ↦ (Iso.homCongr (β_ A K) (Iso.refl (dualizingComplex ℓ X))).trans
    ((boundedConstructibleTensorIhomAdjunction (X := X) K).homEquiv A (dualizingComplex ℓ X))
  constructor
  · intro h A hA f
    exact (E A).symm.injective ((h A hA _).trans (h A hA _).symm)
  · intro h A hA f
    exact (E A).injective ((h A hA _).trans (h A hA _).symm)

theorem middleDuality : MiddleDualityStatement.{u} := by
  intro F _ _ _ ℓ _ _ X _ _ _ n K
  let j : X ⟶ X := 𝟙 X
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  have h := fun m ↦ testInduction ℓ X m ⊤ X j (Set.subset_univ _)
  refine ⟨h n K, (h n K).trans (testDual ℓ X n K), ?_⟩
  let D := verdierDual ℓ (X := X) K
  have h' := (h (-n) D).trans (testDual ℓ X (-n) D)
  rw [neg_neg] at h'
  have := isIso_verdierBiduality ℓ (X := X) K
  let e := asIso (verdierBiduality ℓ (X := X) K)
  exact (show ge ℓ X.left n K ↔ ge ℓ X.left n (verdierDual ℓ (X := X) D) from
    ⟨(ge ℓ X.left n).prop_of_iso e, (ge ℓ X.left n).prop_of_iso e.symm⟩).trans h'.symm

end Langlands.Geometry.Perverse
