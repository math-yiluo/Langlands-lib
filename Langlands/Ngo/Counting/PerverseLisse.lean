import Langlands.Ngo.Counting.LisseTrace
import Langlands.Geometry.Perverse.LisseHeartProof
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree

/-! # Lisse semisimplification in the perverse heart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProEtale
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k]
    (d : ℕ) (K : Heart ℓ X)

/-- The ordinary sheaf in degree `-d`, viewed in the arithmetic lisse category. -/
def lisseOfPerverse (hK : LisseCohomology ℓ K.obj) : LisseSheaf ℓ X :=
  ⟨(adicSheafEquivCondensedMod ℓ X).inverse.obj ((ordinary ℓ X (-(d : ℤ))).obj K.obj),
    isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hK _)⟩

/-- Shift the module associated to a lisse sheaf to degree `-d`. -/
def shiftedAdic (A : LisseSheaf ℓ X) : Db ℓ X :=
  shiftedLisse ℓ d ((adicSheafEquivCondensedMod ℓ X).functor.obj A.obj)
    (IsAdicLisseSheaf.isLocallyFree A.property)

theorem shiftedAdic_iso {A B : LisseSheaf ℓ X} (e : A ≅ B) :
    Nonempty (shiftedAdic d A ≅ shiftedAdic d B) := by
  let f := (adicSheafEquivCondensedMod ℓ X).functor.mapIso ((adicLisseSheaf ℓ X).ι.mapIso e)
  exact ⟨ObjectProperty.isoMk _ ((DerivedCategory.singleFunctor _ (-(d : ℤ))).mapIso f)⟩

/-- On an irreducible base of dimension `d`, the indicated ordinary sheaf recovers
the entire perverse object when its cohomology is lisse. -/
theorem iso_shiftedAdic [IrreducibleSpace X] (a : X ⟶ Spec (.of k))
    (hd : topologicalKrullDim X = (d : ℕ∞)) (hK : LisseCohomology ℓ K.obj) :
    Nonempty (K.obj ≅ shiftedAdic d (lisseOfPerverse d K hK)) := by
  have h₁ := ordinary_of_ge ℓ K.obj 0 d hd.le K.property.2
  have : IrreducibleSpace (Over.mk a).left := inferInstanceAs (IrreducibleSpace X)
  have h₂ := (lisseSupportBound k ℓ (Over.mk a) d hd K.obj hK 0).mp K.property.1
  rw [zero_sub] at h₁ h₂
  obtain ⟨M, ⟨e⟩⟩ := K.obj.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-(d : ℤ))
  let f : (ordinary ℓ X (-(d : ℤ))).obj K.obj ≅ M :=
    (DerivedCategory.homologyFunctor _ (-(d : ℤ))).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app M
  let g := (adicSheafEquivCondensedMod ℓ X).counitIso.app ((ordinary ℓ X (-(d : ℤ))).obj K.obj)
  exact ⟨ObjectProperty.isoMk _ (e ≪≫ (DerivedCategory.singleFunctor _ (-(d : ℤ))).mapIso
    (g ≪≫ f).symm)⟩

section Model

variable (M : LisseMonodromy ℓ X k) (t : Spec (.of (AlgebraicClosure k)) ⟶ X)
    (A : LisseSheaf ℓ X)

/-- A perverse realization of the arithmetic lisse semisimplification of `A`. -/
def LissePerverseModel (d : ℕ) (M : LisseMonodromy ℓ X k)
    (t : Spec (.of (AlgebraicClosure k)) ⟶ X) (A : LisseSheaf ℓ X) (K : Heart ℓ X) : Prop :=
  ∃ B, LisseModel M t A B ∧ Nonempty (K.obj ≅ shiftedAdic d B)

variable {d K M t A} {B D : LisseSheaf ℓ X} {L : Heart ℓ X}

theorem LissePerverseModel.of_cohomology [IrreducibleSpace X] (a : X ⟶ Spec (.of k))
    (hd : topologicalKrullDim X = (d : ℕ∞)) (hK : LisseCohomology ℓ K.obj)
    (hm : LisseModel M t A (lisseOfPerverse d K hK)) : LissePerverseModel d M t A K :=
  ⟨_, hm, iso_shiftedAdic d K a hd hK⟩

theorem LissePerverseModel.iso_of_common (hM : M.IsEquivalenceAt t)
    (hK : LissePerverseModel d M t A K) (hL : LissePerverseModel d M t B L)
    (hA : LisseModel M t A D) (hB : LisseModel M t B D) : Nonempty (K ≅ L) := by
  obtain ⟨A', ha, ⟨i⟩⟩ := hK
  obtain ⟨B', hb, ⟨j⟩⟩ := hL
  obtain ⟨e⟩ := LisseModel.unique _ _ _ _ _ hM ha hA
  obtain ⟨f⟩ := LisseModel.unique _ _ _ _ _ hM hB hb
  obtain ⟨g⟩ := shiftedAdic_iso d (e ≪≫ f)
  exact ⟨ObjectProperty.isoMk _ (i ≪≫ g ≪≫ j.symm)⟩

end Model

section Smooth

variable [Finite k] [Fact (ringChar k ≠ ℓ)]
    (a : X ⟶ Spec (.of k)) [QuasiCompact a] [IsSeparated a] [SmoothOfRelativeDimension d a]

include a in
/-- A lisse sheaf placed in degree `-d` is perverse on a smooth separated
finite type scheme of relative dimension `d` over a finite field. -/
theorem heart_shiftedAdic (A : LisseSheaf ℓ X) : heart ℓ X (shiftedAdic d A) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let M := (adicSheafEquivCondensedMod ℓ X).functor.obj A.obj
  have hM : IsLocallyFree (coeff ℓ X) M := IsAdicLisseSheaf.isLocallyFree A.property
  let Y := Over.mk a
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType a)
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact a)
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated a)
  have : SmoothOfRelativeDimension d Y.hom := inferInstanceAs (SmoothOfRelativeDimension d a)
  have hd := topologicalKrullDim_le_of_smoothOfRelativeDimension a d
  constructor
  · apply le_of_ordinary ℓ _ 0 d hd
    rw [zero_sub]
    exact inferInstanceAs (((DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M).IsLE (-(d : ℤ)))
  intro T hT f
  have ht := le_shift ℓ X _ (-(d : ℤ)) ((d : ℤ) - 1) (by omega) T hT
  let B := lisseSingle ℓ M hM
  let D := verdierDual ℓ (X := Y) B
  obtain ⟨⟨N, ⟨e⟩⟩, pair⟩ := lisseVerdierDual k ℓ Y d M hM
  have hD : D.obj.IsLE (-(2 * d : ℤ)) := DerivedCategory.TStructure.t.isLE_of_iso e.symm _
  have hv := dualizingVanishing k ℓ Y d hd (-(2 * d : ℤ)) ((d : ℤ) - 1) (by omega)
    D _ hD ht
  obtain ⟨E⟩ := pair (T⟦-(d : ℤ)⟧)
  have hz (g : (T⟦-(d : ℤ)⟧).obj ⟶ (DerivedCategory.singleFunctor _ 0).obj M) : g = 0 := by
    have hg : (ObjectProperty.homMk g : T⟦-(d : ℤ)⟧ ⟶ B) = 0 :=
      E.injective ((hv (E _)).trans (hv (E 0)).symm)
    exact congrArg (fun m : T⟦-(d : ℤ)⟧ ⟶ B ↦ m.hom) hg
  apply ObjectProperty.hom_ext
  let i := ((boundedConstructible (coeff ℓ X)).ι.commShiftIso (-(d : ℤ))).app T
  let j := ((DerivedCategory.singleFunctors (Modules ℓ X)).shiftIso (-(d : ℤ)) 0
    (-(d : ℤ)) (by omega)).app M
  suffices ∀ g : T.obj ⟶ (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M, g = 0 from this f.hom
  intro g
  apply (shiftFunctor _ (-(d : ℤ))).map_eq_zero_iff.mp
  rw [← cancel_epi i.hom, comp_zero, ← cancel_mono j.hom, zero_comp]
  exact hz _

include a in
theorem exists_lissePerverseModel (M : LisseMonodromy ℓ X k)
    (t : Spec (.of (AlgebraicClosure k)) ⟶ X) (hM : M.IsEquivalenceAt t)
    (A : LisseSheaf ℓ X) : ∃ K, LissePerverseModel d M t A K := by
  obtain ⟨B, hB⟩ := exists_lisseModel M t A hM
  exact ⟨⟨_, heart_shiftedAdic d a B⟩, B, hB, ⟨Iso.refl _⟩⟩

end Smooth

end Langlands.Ngo.Counting
