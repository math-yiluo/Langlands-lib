import Langlands.Ngo.Counting.SimpleLisse
import Langlands.Ngo.Counting.LisseFactors
import Langlands.Ngo.Counting.Semisimplification
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # The shift of arithmetic lisse sheaves into the middle heart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ProEtale
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k]
    (d : ℕ) (A : LisseSheaf ℓ X)

/-- Ordinary cohomology of the shifted local system in the supporting degree. -/
def ordinaryShiftedIso : (ordinary ℓ X (-(d : ℤ))).obj (shiftedAdic d A) ≅
    (adicSheafEquivCondensedMod ℓ X).functor.obj A.obj :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app _

theorem lisse_shiftedAdic [TopologicalSpace.NoetherianSpace X] :
    LisseCohomology ℓ (shiftedAdic d A) := by
  intro q
  by_cases h : q = -(d : ℤ)
  · subst q
    exact (IsAdicLisseSheaf.isLocallyFree A.property).of_iso (ordinaryShiftedIso d A).symm
  apply isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ X
  apply ProEtale.isLocallyFinitelyPresented_of_isZero
  let M := (adicSheafEquivCondensedMod ℓ X).functor.obj A.obj
  let B := (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M
  rcases lt_or_gt_of_ne h with h | h
  · exact (DerivedCategory.isGE_iff B (-(d : ℤ))).mp inferInstance _ h
  · exact (DerivedCategory.isLE_iff B (-(d : ℤ))).mp inferInstance _ h

variable [Finite k] [Fact (ringChar k ≠ ℓ)]
    (a : X ⟶ Spec (.of k)) [QuasiCompact a] [IsSeparated a] [SmoothOfRelativeDimension d a]

/-- Put an arithmetic lisse sheaf in degree `-d` on a smooth scheme of dimension `d`. -/
def lisseShift : LisseSheaf ℓ X ⥤ Heart ℓ X where
  obj B := ⟨shiftedAdic d B, heart_shiftedAdic d a B⟩
  map f := ⟨⟨(DerivedCategory.singleFunctor _ (-(d : ℤ))).map
    ((adicSheafEquivCondensedMod ℓ X).functor.map f.hom)⟩⟩
  map_id B := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact ((adicSheafEquivCondensedMod ℓ X).functor ⋙
      DerivedCategory.singleFunctor _ (-(d : ℤ))).map_id B.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact ((adicSheafEquivCondensedMod ℓ X).functor ⋙
      DerivedCategory.singleFunctor _ (-(d : ℤ))).map_comp f.hom g.hom

instance : (lisseShift (ℓ := ℓ) d a).Additive where
  map_add := by
    intro B C f g
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact ((adicSheafEquivCondensedMod ℓ X).functor ⋙
      DerivedCategory.singleFunctor _ (-(d : ℤ))).map_add (f := f.hom) (g := g.hom)

theorem simple_lisseShift [IsAffine X] [IrreducibleSpace X]
    (hi : IsIrreducibleAdicLocalSystem A.obj) : Simple ((lisseShift d a).obj A) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian X := ⟨⟩
  apply simple_of_irreducible (Fact.out : ringChar k ≠ ℓ) a d ((lisseShift d a).obj A) (lisse_shiftedAdic d A)
  let E := adicSheafEquivCondensedMod ℓ X
  exact hi.of_iso (E.unitIso.app _ ≪≫ E.inverse.mapIso (ordinaryShiftedIso d A).symm)

/-- Exactness is tested in the ambient category of adic sheaves. -/
theorem shortExact_lisseShift (P : ShortComplex (LisseSheaf ℓ X))
    (hP : (P.map (adicLisseSheaf ℓ X).ι).ShortExact) :
    (P.map (lisseShift d a)).ShortExact := by
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have hc := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X a 0
  apply (heart_shortExact_iff ℓ hc _).mpr
  have hQ := hP.map_of_exact (adicSheafEquivCondensedMod ℓ X).functor
  have hT := hQ.map_of_exact (HomologicalComplex.single _ (ComplexShape.up ℤ) (-(d : ℤ)))
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let S := P.map (lisseShift d a)
  let δ : S.X₃.obj.obj ⟶ S.X₁.obj.obj⟦(1 : ℤ)⟧ := DerivedCategory.triangleOfSESδ hT
  let e := I.commShiftIso (1 : ℤ)
  refine ⟨ObjectProperty.homMk (δ ≫ e.inv.app S.X₁.obj), ?_⟩
  change Triangle.mk S.f.hom.hom S.g.hom.hom ((δ ≫ e.inv.app S.X₁.obj) ≫
    e.hom.app S.X₁.obj) ∈ distTriang (DerivedCategory (Modules ℓ X))
  rw [Category.assoc, Iso.inv_hom_id_app]
  change Triangle.mk S.f.hom.hom S.g.hom.hom (δ ≫ 𝟙 (S.X₁.obj.obj⟦(1 : ℤ)⟧)) ∈ distTriang _
  rw [Category.comp_id]
  exact DerivedCategory.triangleOfSES_distinguished hT

/-- Splitting a filtration by irreducible local systems computes a
semisimplification in the perverse heart. -/
theorem LisseFactors.semisimplification [IsAffine X] [IrreducibleSpace X]
    {A B : LisseSheaf ℓ X} (h : LisseFactors A B) :
    Semisimplification ((lisseShift d a).obj A) ((lisseShift d a).obj B) := by
  let J := lisseShift (ℓ := ℓ) d a
  apply h (fun G H => Semisimplification (J.obj G) (J.obj H))
  · intro G hG
    have h0 : IsZero G := by
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _ (hG.eq_of_src _ _)
    exact .zero (J.map_isZero h0)
  · exact fun G hG => .simple (simple_lisseShift d G a hG)
  · exact fun P _ hp hq h₁ h₃ => .split (shortExact_lisseShift d a P hp) (hq.map J) h₁ h₃

include a in
/-- Pass from a shifted lisse realization to a semisimplification in the
arithmetic perverse heart. -/
theorem semisimplification_of_shiftedModel [IsAffine X] [IrreducibleSpace X]
    (M : LisseMonodromy ℓ X k) (t : Spec (.of (AlgebraicClosure k)) ⟶ X)
    (hM : M.IsEquivalenceAt t) {K S : Heart ℓ X} {A : LisseSheaf ℓ X}
    (j : K.obj ≅ shiftedAdic d A) (hS : LissePerverseModel d M t A S) :
    Semisimplification K S := by
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  obtain ⟨B, h⟩ := exists_lisseFactors t A
  obtain ⟨C, hc, ⟨i⟩⟩ := hS
  obtain ⟨e⟩ := LisseModel.unique M t A B C hM (h.lisseModel t M hM) hc
  obtain ⟨f⟩ := shiftedAdic_iso d e
  exact (h.semisimplification d a).iso (ObjectProperty.isoMk _ j.symm)
    (ObjectProperty.isoMk _ (f ≪≫ i.symm))

include a in
/-- A shifted realization of the arithmetic semisimple monodromy is an
actual semisimplification of the input perverse sheaf. -/
theorem semisimplification_of_lisseModel [IsAffine X] [IrreducibleSpace X]
    (M : LisseMonodromy ℓ X k) (t : Spec (.of (AlgebraicClosure k)) ⟶ X)
    (hM : M.IsEquivalenceAt t) {K S : Heart ℓ X} (hK : LisseCohomology ℓ K.obj)
    (hS : LissePerverseModel d M t (lisseOfPerverse d K hK) S) : Semisimplification K S := by
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  obtain ⟨j⟩ := iso_shiftedAdic d K a (topologicalKrullDim_eq_of_smoothOfRelativeDimension a d) hK
  exact semisimplification_of_shiftedModel d a M t hM j hS

end Langlands.Ngo.Counting
