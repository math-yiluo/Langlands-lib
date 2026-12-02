import Langlands.AlgebraicGeometry.Modules.CechResolution.LineBundleBaseChange
import Langlands.AlgebraicGeometry.Modules.FibreCohomologyBaseChange
import Langlands.AlgebraicGeometry.Picard.AffineNilpotentLineBundle

/-! # Lifting sections across the dual-number augmentation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.SchemeModule
open scoped TensorProduct

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]

/-- The augmentation of the ring of dual numbers over a field. -/
abbrev dualNumberReduction (k : Type u) [Field k] :
    CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom

private theorem dualNumber_field_factor {K : Type u} [Field K]
    (ψ : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of K) :
    ∃ φ : CommRingCat.of k ⟶ CommRingCat.of K, dualNumberReduction k ≫ φ = ψ := by
  refine ⟨CommRingCat.ofHom (ψ.hom.comp (TrivSqZeroExt.inlHom k k)), ?_⟩
  ext1
  apply RingHom.ext
  intro z
  change ψ (TrivSqZeroExt.inl z.fst) = ψ z
  have hz : ψ (TrivSqZeroExt.inr z.snd) = 0 := by
    apply mul_self_eq_zero.mp
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  calc
    ψ (TrivSqZeroExt.inl z.fst) =
        ψ (TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd) := by
      rw [map_add, hz, add_zero]
    _ = ψ z := by rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq]

variable {X Y : Scheme.{u}} {p : X ⟶ Spec (.of (DualNumber k))}
  {i : Y ⟶ X} {q : Y ⟶ Spec (.of k)}

private theorem geometricFibreCohomologyDegreeZero_dualNumber [IsProper p]
    (h : IsPullback i q p (Spec.map (dualNumberReduction k)))
    (L : Picard.LineBundle X)
    (hL : ∀ n : ℕ, 0 < n → IsZero
      ((relativeCohomology q n).obj ((Scheme.Modules.pullback i).obj L.obj))) :
    GeometricFibreCohomologyDegreeZero p L
      (Module.finrank k ((relativeCohomology q 0).obj ((Scheme.Modules.pullback i).obj L.obj))) := by
  intro K _ _ ψ Z z fz hpb
  obtain ⟨φ, hφ⟩ := dualNumber_field_factor ψ
  have hcomp : Spec.map φ ≫ Spec.map (dualNumberReduction k) = Spec.map ψ := by
    rw [← Spec.map_comp, hφ]
  let j : Z ⟶ Y := h.lift z (fz ≫ Spec.map φ) (by rw [Category.assoc, hcomp]; exact hpb.w)
  have hj : j ≫ i = z := h.lift_fst _ _ _
  have hq : j ≫ q = fz ≫ Spec.map φ := h.lift_snd _ _ _
  have hs : IsPullback j fz q (Spec.map φ) :=
    IsPullback.of_right (by rw [hj, hcomp]; exact hpb) hq h
  have : IsProper q := MorphismProperty.of_isPullback h inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : IsAffineHom j := MorphismProperty.of_isPullback hs.flip inferInstance
  let L₀ := (Picard.LineBundle.pullback i).obj L
  let e (n : ℕ) : (ModuleCat.extendScalars φ.hom).obj ((relativeCohomology q n).obj L₀.obj) ≅
      (relativeCohomology fz n).obj ((Scheme.Modules.pullback z).obj L.obj) :=
    Langlands.AlgebraicGeometry.Modules.CechResolution.lineBundleScalarBaseChangeIso
      j φ q fz hs.w L₀ hs (RingHom.Flat.of_isField (Field.toIsField k) φ.hom) n ≪≫
      (relativeCohomology fz n).mapIso (((Scheme.Modules.pullbackComp j i).app L.obj) ≪≫
        eqToIso (congrArg (fun a : Z ⟶ X ↦ (Scheme.Modules.pullback a).obj L.obj) hj))
  refine ⟨fun n hn ↦ ((ModuleCat.extendScalars φ.hom).map_isZero (hL n hn)).of_iso (e n).symm, ?_⟩
  rw [← (e 0).toLinearEquiv.finrank_eq]
  let : Algebra k K := φ.hom.toAlgebra
  change Module.finrank K (K ⊗[k] ((relativeCohomology q 0).obj L₀.obj)) = _
  exact Module.finrank_baseChange

/-- For a line bundle on a smooth proper scheme over the dual numbers, restriction of sections
to the special fibre is surjective if the restricted bundle has vanishing positive cohomology. -/
theorem surjective_pullbackSection_dualNumber [Smooth p] [IsProper p]
    (h : IsPullback i q p (Spec.map (dualNumberReduction k)))
    (L : Picard.LineBundle X)
    (hL : ∀ n : ℕ, 0 < n → IsZero
      ((relativeCohomology q n).obj ((Scheme.Modules.pullback i).obj L.obj))) :
    Function.Surjective (pullbackSection i L.obj) := by
  obtain ⟨_, _, _, hbc⟩ := sections_of_geometricFibreCohomologyDegreeZero p L
    (geometricFibreCohomologyDegreeZero_dualNumber h L hL)
  have := hbc _ (dualNumberReduction k) _ i q h
  intro s
  obtain ⟨t, ht⟩ :=
    (ModuleCat.epi_iff_surjective (scalarSectionsBaseChangeMap _ p q i h.w L.obj)).1 inferInstance s
  obtain ⟨v, rfl⟩ := Picard.oneTensor_surjective (dualNumberReduction k)
    (fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩) _ t
  exact ⟨v, (Picard.pullbackSection_eq_unit i L.obj v).trans
    ((scalarSectionsBaseChangeMap_one_tmul (dualNumberReduction k) p q i h.w L.obj v).symm.trans
      ht)⟩

end Langlands.AbelianScheme
