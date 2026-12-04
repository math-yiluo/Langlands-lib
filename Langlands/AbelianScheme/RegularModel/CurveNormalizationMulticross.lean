import Langlands.AbelianScheme.CurveAffineNormalizationSupport
import Langlands.AbelianScheme.CurveNormalizationBranchDVR
import Langlands.AbelianScheme.RegularModel.FiniteCurveMulticrossCriterion
import Langlands.AlgebraicGeometry.CompletionAlgebraEquiv
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.RingTheory.CompletionRegularLocal

/-! # The completed local criterion for the normalization of a reduced curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X]
  [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]

private theorem normalization_branch_localization_isDVR
    (hdim : topologicalKrullDim X ≤ 1) {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∉ p.smoothLocus) (hcl : IsClosed ({x} : Set X)) (hxU : x ∈ U) :
    let ν := fromSmoothLocusNormalization p
    letI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
    letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
    let y := pointOfClosedPoint p x hcl
    let hy : y default ∈ U := by simpa [y] using hxU
    let m := RingHom.ker (Scheme.Hom.affinePoint y hU hy)
    ∀ q : m.primesOver Γ(smoothLocusNormalization p, ν ⁻¹ᵁ U),
      ∃ _ : IsDomain (Localization.AtPrime q.val), IsDiscreteValuationRing (Localization.AtPrime q.val) := by
  let N := smoothLocusNormalization p
  let ν := fromSmoothLocusNormalization p
  letI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
  letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  let y := pointOfClosedPoint p x hcl
  have hy : y default ∈ U := by simpa [y] using hxU
  let m := RingHom.ker (Scheme.Hom.affinePoint y hU hy)
  let E := affineBranchIdealEquiv p ν hU hy (pointOfClosedPoint_comp p x hcl)
  let W := ν ⁻¹ᵁ U
  let hW := hU.preimage ν
  change ∀ q : m.primesOver Γ(N, W), ∃ _ : IsDomain (Localization.AtPrime q.val),
    IsDiscreteValuationRing (Localization.AtPrime q.val)
  intro q
  let b := E.symm q
  let q' : PrimeSpectrum Γ(N, W) := ⟨q.val, inferInstance⟩
  let z := hW.fromSpec q'
  have hb : b.val default = z := by
    let e := ν.geometricFiberEquivPointsOver y hU hy
    have hb' : (e.symm (e b)).val default = z := by
      rw [Scheme.Hom.geometricFiberEquivPointsOver_symm_apply_default]
      apply congrArg hW.fromSpec
      apply PrimeSpectrum.ext
      exact congrArg Subtype.val (E.apply_symm_apply q)
    simpa only [e.symm_apply_apply] using hb'
  have hcomp : b.val ≫ ν ≫ p = 𝟙 _ := by
    rw [← Category.assoc, b.property, pointOfClosedPoint_comp]
  have hz : IsClosed ({z} : Set N) := by
    rw [← hb]
    have h := ((pointEquivClosedPoint (ν ≫ p)) ⟨b.val, hcomp⟩).property
    change IsClosed ({b.val (IsLocalRing.closedPoint k)} : Set N) at h
    have he : (IsLocalRing.closedPoint k : Spec (.of k)) = (default : Spec (.of k)) :=
      Subsingleton.elim _ _
    exact (congrArg (fun s : Spec (.of k) ↦ IsClosed ({b.val s} : Set N)) he).mp h
  have hzns : ν z ∉ p.smoothLocus := by
    rw [← hb, ← Scheme.Hom.comp_apply, b.property, pointOfClosedPoint_apply]
    exact hx
  obtain ⟨hd, hv⟩ := normalization_isDiscreteValuationRing_stalk_of_nonsmooth p hdim z hz hzns
  haveI : IsDomain (N.presheaf.stalk z) := hd
  haveI : IsDiscreteValuationRing (N.presheaf.stalk z) := hv
  have hzW : z ∈ W := (Set.ext_iff.mp hW.range_fromSpec z).mp ⟨q', rfl⟩
  letI := TopCat.Presheaf.algebra_section_stalk N.presheaf ⟨z, hzW⟩
  haveI : IsLocalization q.val.primeCompl (N.presheaf.stalk z) := hW.isLocalization_stalk' q' hzW
  let e : Localization.AtPrime q.val ≃+* N.presheaf.stalk z :=
    (IsLocalization.algEquiv q.val.primeCompl (Localization.AtPrime q.val) (N.presheaf.stalk z)).toRingEquiv
  haveI : IsDomain (Localization.AtPrime q.val) := e.isDomain_iff.mpr hd
  exact ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- At a nonsmooth closed point of a reduced proper curve, equality of all branch residues
characterizes the normalization image precisely when the completed local ring is multicross. -/
theorem affineBranchDiagonal_iff_isMulticrossPoint (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : x ∉ p.smoothLocus) (hcl : IsClosed ({x} : Set X))
    {U : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U)
    (hisol : ∀ y ∈ U, y ∉ p.smoothLocus → y = x) :
    let ν := fromSmoothLocusNormalization p
    letI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
    affineBranchDiagonal p ν x hcl hU hxU ↔ IsMulticrossPoint p x := by
  let N := smoothLocusNormalization p
  let ν := fromSmoothLocusNormalization p
  haveI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
  haveI : Surjective ν := (curveSmoothLocusNormalization_properties p hdim).2.1
  haveI : IsDominant ν := ⟨ν.surjective.denseRange⟩
  haveI : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  let A := Γ(X, U)
  let B := Γ(N, ν ⁻¹ᵁ U)
  letI : Algebra k A := openSectionAlgebra p U
  letI : Algebra k B := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  letI : Algebra A B := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  haveI : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((affineAppAlgHom p ν hU).commutes a).symm
  haveI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : Module.Finite A B := Scheme.Hom.finite_affineAlgebra ν hU
  let y := pointOfClosedPoint p x hcl
  have hy : y default ∈ U := by simpa [y] using hxU
  let hycomp := pointOfClosedPoint_comp p x hcl
  let ε := affineRationalEvaluation p hU hy hycomp
  let m : PrimeSpectrum A := ⟨RingHom.ker ε.toRingHom, RingHom.ker_isPrime _⟩
  have hm : m = hU.primeIdealOf ⟨x, hxU⟩ := by
    apply PrimeSpectrum.ext
    change RingHom.ker (Scheme.Hom.affinePoint y hU hy) = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    rw [ker_affinePoint hU hy]
    exact congrArg (fun z : U ↦ (hU.primeIdealOf z).asIdeal)
      (Subtype.ext (pointOfClosedPoint_apply p x hcl default))
  let E := affineBranchIdealEquiv p ν hU hy hycomp
  let ρ (q : m.asIdeal.primesOver B) := affineBranchEvaluation p ν hU hy hycomp (E.symm q)
  have hρ (q : m.asIdeal.primesOver B) : RingHom.ker (ρ q).toRingHom = q.val :=
    (affineBranchIdealEquiv_apply p ν hU hy hycomp (E.symm q)).symm.trans
      (congrArg Subtype.val (E.apply_symm_apply q))
  obtain ⟨z, hz⟩ := ν.surjective (y default)
  obtain ⟨b, -⟩ := Scheme.Hom.GeometricFiber.exists_apply_default_eq ν y z hz
  haveI : Nonempty (m.asIdeal.primesOver B) := ⟨E b⟩
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
  let L := Localization.AtPrime m.asIdeal
  let C := primeLocalCompletion A m
  let e : L ≃ₐ[k] X.presheaf.stalk x :=
    (congrArg (fun z : PrimeSpectrum A ↦
      Localization.AtPrime z.asIdeal ≃ₐ[k] X.presheaf.stalk x) hm.symm).mp
      (affineStalkAlgEquiv p hU x hxU)
  let eC := maximalIdealCompletionAlgEquiv e
  have hC : ¬ IsRegularLocalRing C := by
    intro hreg
    haveI : IsRegularLocalRing L := (AdicCompletion.isRegularLocalRing_iff L).mpr hreg
    haveI : IsRegularLocalRing (X.presheaf.stalk x) := .of_ringEquiv e.toRingEquiv
    exact hx (p.mem_smoothLocus_of_isRegularLocalRing hcl)
  have hQ : Module.support A (finiteExtensionQuotient A B) ⊆ {m} := by
    rw [hm]
    exact affineNormalizationQuotient_support_subset ν hU hxU p.smoothLocus
      (fun W hW ↦ isIso_app_fromSmoothLocusNormalization p hW) hisol
  have h := completed_multicross_iff_diagonalResidues m ε rfl ρ hρ
    (fun q a ↦ affineBranchEvaluation_affineAppAlgHom p ν hU hy hycomp (E.symm q) a)
    (ν.app_injective U) hQ (normalization_branch_localization_isDVR p hdim hU hx hcl hxU) hC
  have hdiag : affineBranchDiagonal p ν x hcl hU hxU ↔
      ∀ b ∈ diagonalResidueSubalgebra ρ, ∃ a : A, algebraMap A B a = b := by
    constructor
    · intro hd b hb
      apply hd b
      intro i j
      simpa only [ρ, E.symm_apply_apply] using hb (E i) (E j)
    · intro hd b hb
      exact hd b (fun i j ↦ hb (E.symm i) (E.symm j))
  refine hdiag.trans (h.trans ?_)
  change (∃ r, 2 ≤ r ∧ Nonempty (C ≃ₐ[k] multicrossRing k r)) ↔
    ∃ r, 2 ≤ r ∧ Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) ≃ₐ[k] multicrossRing k r)
  exact ⟨fun ⟨r, hr, ⟨f⟩⟩ ↦ ⟨r, hr, ⟨eC.symm.trans f⟩⟩,
    fun ⟨r, hr, ⟨f⟩⟩ ↦ ⟨r, hr, ⟨eC.trans f⟩⟩⟩

end Langlands.AbelianScheme
