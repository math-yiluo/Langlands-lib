import Langlands.AbelianScheme.RegularModel.CurveGenusAffineBaseChange
import Langlands.AlgebraicGeometry.Modules.ClosedImmersionArithmeticGenus
import Langlands.AbelianScheme.RegularModel.FiniteConstantFieldBaseChange
import Langlands.AlgebraicGeometry.CurveConstantField
import Langlands.AlgebraicGeometry.SchemeLocalDimensionBaseChangeProof
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-! # The genus of a reduced scalar extension of a curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct TopologicalSpace

namespace Langlands.AbelianScheme

/-- The two maps from the spectrum of the scalar tensor product to the
spectra of the factors give the cartesian square of scalar extensions. -/
theorem isPullback_spec_tensorProduct_fields
    (k κ L : Type u) [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra k L] :
    let A := L ⊗[k] κ
    let : Algebra κ A := Algebra.TensorProduct.rightAlgebra
    IsPullback (Spec.algebraMap κ A) (Spec.algebraMap L A)
      (Spec.algebraMap k κ) (Spec.algebraMap k L) := by
  let A := L ⊗[k] κ
  let : Algebra κ A := Algebra.TensorProduct.rightAlgebra
  let a := Spec.algebraMap k κ
  let b := Spec.algebraMap k L
  let ρ := Spec.algebraMap κ A
  let lA := Spec.algebraMap L A
  let e := (pullbackSpecIso k L κ).symm
  have he₁ : e.hom ≫ pullback.fst b a = lA := pullbackSpecIso_inv_fst' k L κ
  have he₂ : e.hom ≫ pullback.snd b a = ρ := pullbackSpecIso_inv_snd k L κ
  have h : CommSq lA ρ b a := ⟨by
    rw [← he₁, ← he₂, Category.assoc, Category.assoc, pullback.condition]⟩
  exact (IsPullback.of_iso_pullback h e he₁ he₂).flip

open Langlands.AlgebraicGeometry.SchemeFiberGeometry in
/-- Extension of the ground field preserves local dimension at the
corresponding point, so it does not increase global dimension. -/
theorem topologicalKrullDim_pullback_fieldExtension_le
    (k L : Type u) [Field k] [Field L] [Algebra k L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    topologicalKrullDim (pullback p (Spec.algebraMap k L) : Scheme.{u}) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq_iSup_at]
  exact iSup_le fun z ↦ (topologicalKrullDimAt_fieldExtension k L X p z).trans_le
    (topologicalKrullDimAt_le (pullback.fst p (Spec.algebraMap k L) z))

private theorem exists_closedImmersion_reduction_of_surjective
    {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsClosedImmersion i] [Surjective i] :
    ∃ r : Z.nilradical.subscheme ⟶ Y, IsClosedImmersion r ∧ r ≫ i = Z.nilradical.subschemeι := by
  let t := Z.nilradical.subschemeι
  let : IsReduced Z.nilradical.subscheme := isReduced_nilradical_subscheme Z
  have hrange : Set.range t ⊆ (i.ker.support : Set Z) := by
    rw [Scheme.Hom.support_ker, i.surjective.range_eq, closure_univ]
    exact Set.subset_univ _
  obtain ⟨s, hs⟩ := (i.ker.exists_lift_subschemeι_iff_range_subset_support t).mpr hrange
  let e := i.toImage
  let : IsIso e := inferInstanceAs (IsIso i.toImage)
  let r := s ≫ inv e
  have hr : r ≫ i = t := by
    have hi : inv e ≫ i = i.imageι := by
      rw [IsIso.inv_comp_eq]
      exact (Scheme.Hom.toImage_imageι i).symm
    change (s ≫ inv e) ≫ i = t
    rw [Category.assoc, hi]
    exact hs
  have : IsClosedImmersion (r ≫ i) := hr.symm ▸ inferInstanceAs (IsClosedImmersion t)
  exact ⟨r, IsClosedImmersion.of_comp r i, hr⟩

/-- After base change to `L`, the reduction of a proper curve defined over the
finite extension `κ` has first cohomology bounded by the genus over `κ` times
the dimension of the reduced scalar algebra. -/
theorem arithmeticGenus_reduction_fieldExtension_le_finrank
    (k κ L : Type u) [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra k L]
    [Module.Finite k κ] {C : Scheme.{u}} (f : C ⟶ Spec (.of κ)) [IsProper f]
    (hdim : topologicalKrullDim C ≤ 1) :
    let p := f ≫ Spec.algebraMap k κ
    let b := Spec.algebraMap k L
    let Z := pullback p b
    let : Z.nilradical.subscheme.Over (Spec (.of L)) := ⟨Z.nilradical.subschemeι ≫ pullback.snd p b⟩
    let : C.Over (Spec (.of κ)) := ⟨f⟩
    let A := L ⊗[k] κ
    Scheme.arithmeticGenus L Z.nilradical.subscheme ≤
      Module.finrank L (A ⧸ nilradical A) * Scheme.arithmeticGenus κ C := by
  let a := Spec.algebraMap k κ
  let b := Spec.algebraMap k L
  let p := f ≫ a
  let Z := pullback p b
  let α := pullback.fst p b
  let q := pullback.snd p b
  let A := L ⊗[k] κ
  let B := A ⧸ nilradical A
  let : Algebra κ A := Algebra.TensorProduct.rightAlgebra
  let ρ := Spec.algebraMap κ A
  let lA := Spec.algebraMap L A
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A)))
  let bκ := Spec.algebraMap κ B
  let bL := Spec.algebraMap L B
  let R := Z.nilradical.subscheme
  let r := Z.nilradical.subschemeι
  let W := pullback f bκ
  let w := pullback.snd f bκ
  let u := pullback.fst f bκ
  let : R.Over (Spec (.of L)) := ⟨r ≫ q⟩
  let : W.Over (Spec (.of L)) := ⟨w ≫ bL⟩
  let : C.Over (Spec (.of κ)) := ⟨f⟩
  have hρ : j ≫ ρ = bκ := by
    dsimp only [j, ρ, bκ, Spec.algebraMap]
    rw [← Spec.map_comp]
    rfl
  have hlA : j ≫ lA = bL := by
    dsimp only [j, lA, bL, Spec.algebraMap]
    rw [← Spec.map_comp]
    rfl
  have hT : IsPullback ρ lA a b := isPullback_spec_tensorProduct_fields k κ L
  have hZ : IsPullback α q p b := IsPullback.of_hasPullback p b
  let v := hT.lift (α ≫ f) q (by rw [Category.assoc, hZ.w])
  have hv : IsPullback α v f ρ := hZ.of_bot' hT
  have hvq : v ≫ lA = q := hT.lift_snd _ _ _
  have hW : IsPullback u w f (j ≫ ρ) := hρ.symm ▸ IsPullback.of_hasPullback f bκ
  let i := hv.flip.lift (w ≫ j) u (by rw [Category.assoc, ← hW.w])
  have hi : IsPullback i w v j := (hW.flip.of_bot' hv.flip).flip
  have hiL : i ≫ q = w ≫ bL := by
    rw [← hvq, ← Category.assoc, hi.w, Category.assoc, hlA]
  let : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hj : Surjective j := ⟨(PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2⟩
  let : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hi.flip inferInstance
  let : Surjective i := MorphismProperty.of_isPullback (P := @Surjective) hi.flip hj
  obtain ⟨s, hs, hsi⟩ := exists_closedImmersion_reduction_of_surjective i
  let : IsClosedImmersion s := hs
  let : IsFinite a := Langlands.AlgebraicGeometry.isFinite_specMap_algebraMap
  let : IsProper p := inferInstanceAs (IsProper (f ≫ a))
  let : IsProper q := inferInstanceAs (IsProper (pullback.snd p b))
  let : IsProper (w ≫ bL) := hiL ▸ inferInstanceAs (IsProper (i ≫ q))
  have hdimZ : topologicalKrullDim Z ≤ 1 :=
    (topologicalKrullDim_pullback_fieldExtension_le k L p).trans hdim
  have hdimW := i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdimZ
  have hstruct : s ≫ (w ≫ bL) = r ≫ q := by
    rw [← hiL, ← Category.assoc, hsi]
  have hle := Langlands.AlgebraicGeometry.Modules.arithmeticGenus_le_of_isClosedImmersion (w ≫ bL) s hdimW
  have hle' : Scheme.arithmeticGenus L R ≤ Scheme.arithmeticGenus L W := by
    rw [hstruct] at hle
    exact hle
  exact hle'.trans_eq (arithmeticGenus_pullback_of_affine_algebra κ L B f)

end Langlands.AbelianScheme
