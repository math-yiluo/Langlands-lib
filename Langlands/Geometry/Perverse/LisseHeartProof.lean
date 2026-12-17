import Langlands.Geometry.Perverse.LisseHeart
import Langlands.Geometry.Perverse.MiddleTruncationProof
import WeilConjectures.CategoryTheory.Triangulated.TStructure.Homology
import Langlands.Geometry.Perverse.LisseSupportBoundProof
import Langlands.Geometry.Perverse.LisseCokernel

/-! # Perverse objects with lisse cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- Cokernels of lisse sheaves are lisse over the field coefficients. -/
theorem lisseCokernel [TopologicalSpace.NoetherianSpace X]
    {M N : Modules ℓ X} (f : M ⟶ N)
    (hM : ProEtale.IsLocallyFree (coeff ℓ X) M)
    (hN : ProEtale.IsLocallyFree (coeff ℓ X) N) :
    ProEtale.IsLocallyFree (coeff ℓ X) (cokernel f) :=
  isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ X
    (locallyPresentedCokernel (Profinite.padicAlgClRingObj ℓ) f hM hN)

section Smooth

variable (F : Type u) [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
  [IsAffine X] [IrreducibleSpace X] (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a]
  [QuasiCompact a] (d : ℕ) [SmoothOfRelativeDimension d a]

include hF hne a in
/-- Put a lisse sheaf in the heart by placing it in degree `-d`. -/
theorem heart_shiftedLisse (M : Modules ℓ X) (hM : ProEtale.IsLocallyFree (coeff ℓ X) M) :
    heart ℓ X (shiftedLisse ℓ d M hM) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian X := ⟨⟩
  constructor
  · apply le_of_ordinary ℓ _ 0 d (topologicalKrullDim_le_of_smoothOfRelativeDimension a d)
    rw [zero_sub]
    exact inferInstanceAs (((DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M).IsLE (-(d : ℤ)))
  intro A hA f
  apply ObjectProperty.hom_ext
  have ha := le_shift ℓ X _ (-(d : ℤ)) ((d : ℤ) - 1) (by omega) A hA
  let e := ((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso (-(d : ℤ))).app A
  let e' := ((DerivedCategory.singleFunctors (Modules ℓ X)).shiftIso (-(d : ℤ)) 0
    (-(d : ℤ)) (by omega)).app M
  suffices ∀ g : A.obj ⟶ (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M, g = 0 from this f.hom
  intro g
  apply (shiftFunctor _ (-(d : ℤ))).map_eq_zero_iff.mp
  rw [← cancel_epi e.hom, comp_zero, ← cancel_mono e'.hom, zero_comp]
  exact smoothOrthogonality F hF ℓ hne X a d M hM _ ha _

end Smooth

set_option maxHeartbeats 1000000 in
private theorem simpleLisse [TopologicalSpace.NoetherianSpace X] [Abelian (Heart ℓ X)]
    (d : ℕ)
    (h : ∀ (N : Modules ℓ X) (hN : ProEtale.IsLocallyFree (coeff ℓ X) N),
      heart ℓ X (shiftedLisse ℓ d N hN))
    (M : Modules ℓ X) (hM : ProEtale.IsLocallyFree (coeff ℓ X) M)
    [Simple (⟨_, h M hM⟩ : Heart ℓ X)] : IrreducibleLisse ℓ M := by
  let S := DerivedCategory.singleFunctor (Modules ℓ X) (-(d : ℤ))
  let A : Heart ℓ X := ⟨_, h M hM⟩
  refine ⟨hM, fun hz ↦ ?_, ?_⟩
  · apply id_nonzero A
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (S.map_isZero hz).eq_of_src _ _
  intro N hN f _ hf
  let B : Heart ℓ X := ⟨_, h N hN⟩
  let C : Heart ℓ X := ⟨_, h (cokernel f) (lisseCokernel ℓ f hN hM)⟩
  let g : B ⟶ A := ⟨⟨S.map f⟩⟩
  let p : A ⟶ C := ⟨⟨S.map (cokernel.π f)⟩⟩
  have hg : g ≠ 0 := fun he ↦ hf (S.map_eq_zero_iff.mp
    (congrArg (fun t : B ⟶ A ↦ t.hom.hom) he))
  have : Epi g := epi_of_nonzero_to_simple hg
  have hp : p = 0 := by
    rw [← cancel_epi g, comp_zero]
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    change S.map f ≫ S.map (cokernel.π f) = 0
    rw [← S.map_comp, cokernel.condition, S.map_zero]
  have : Epi f := Preadditive.epi_of_cokernel_zero
    (S.map_eq_zero_iff.mp (congrArg (fun t : A ⟶ C ↦ t.hom.hom) hp))
  exact isIso_of_mono_of_epi f

set_option maxHeartbeats 1000000 in
theorem lisseHeart : LisseHeartStatement.{u} := by
  intro F _ hF ℓ _ hne X _ _ a _ _ d _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian X := ⟨⟩
  let : Abelian (Heart ℓ X) :=
    (middleTStructure ℓ X (hasMiddleCut F hF ℓ hne X a 0)).abelianHeartFullSubcategory
  have h := heart_shiftedLisse ℓ F hF hne a d
  refine ⟨h, fun K hl ↦ ?_⟩
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension a d
  have h₁ := ordinary_of_ge ℓ K.obj 0 d hd.le K.property.2
  have : IrreducibleSpace (Over.mk a).left := inferInstanceAs (IrreducibleSpace X)
  have h₂ := (lisseSupportBound F ℓ (Over.mk a) d hd K.obj hl 0).mp K.property.1
  rw [zero_sub] at h₁ h₂
  obtain ⟨M, ⟨e⟩⟩ := K.obj.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-(d : ℤ))
  have hM := (hl (-(d : ℤ))).of_iso
    ((DerivedCategory.homologyFunctor _ (-(d : ℤ))).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app M)
  let i : K.obj ≅ shiftedLisse ℓ d M hM := ObjectProperty.isoMk _ e
  refine ⟨M, hM, ⟨i⟩, fun _ ↦ ?_⟩
  have : Simple (⟨_, h M hM⟩ : Heart ℓ X) :=
    Simple.of_iso (ObjectProperty.isoMk _ i.symm : _ ≅ K)
  exact simpleLisse ℓ d h M hM

end Langlands.Geometry.Perverse
