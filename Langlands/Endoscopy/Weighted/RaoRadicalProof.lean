import Langlands.Endoscopy.Weighted.RaoRadical
import Langlands.Endoscopy.Weighted.RaoRadicalCoordinates
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.SimultaneousTransfer.FilteredJacobian
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.UnipotentUnipotenceProof
import Langlands.GroupScheme.Dynamic.CentralizerDeterminantAutomorphism
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionFixes

/-! # Filtered exponential coordinates and Haar measure on the outer radical: proof -/

noncomputable section
open Classical Topology MeasureTheory
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

section Measure

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : MeasurableSpace F := borel F

private local instance : BorelSpace F := ⟨rfl⟩

private local instance : SecondCountableTopology F :=
  Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F

/-- A Haar measure on a group with filtered exponential coordinates is carried by the
coordinates to an additive Haar measure. -/
theorem isAddHaarMeasure_map_symm_of_filtered {m : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (W : ℕ → Submodule F (Fin m → F)) (r : ℕ) (h₀ : W 0 = ⊤) (hr : W r = ⊥) (hW : Antitone W)
    (E : (Fin m → F) ≃ₜ H)
    (hmul : ∀ i a b s t, s ∈ W i → t ∈ W i →
      E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (i + 1)) :
    (ν.map E.symm).IsAddHaarMeasure := by
  have hinv : ∀ t : Fin m → F, (ν.map E.symm).map (t + ·) = ν.map E.symm := by
    intro t
    let f : H → H := fun h => E (t + E.symm h)
    have hf : Continuous f := E.continuous.comp ((continuous_const_add t).comp E.symm.continuous)
    have h := (SimultaneousTransfer.ParabolicChart.map_of_filtered ν W r h₀ hr hW E hmul
      LinearMap.id (fun _ _ h => h) Function.injective_id f hf (fun i x w hw => by
        simp only [f, Homeomorph.symm_apply_apply, LinearMap.id_apply]
        rw [show t + (x + w) - (t + x) - w = 0 by abel]
        exact zero_mem _)).2
    simp only [LinearMap.det_id, map_one, Real.toNNReal_one, ENNReal.coe_one, inv_one,
      one_smul] at h
    rw [Measure.map_map (measurable_const_add t) E.symm.continuous.measurable]
    have he : (t + ·) ∘ E.symm = E.symm ∘ f := funext fun h => by simp [f]
    rw [he, ← Measure.map_map E.symm.continuous.measurable hf.measurable, h]
  have : (ν.map E.symm).IsAddLeftInvariant := ⟨fun t => hinv t⟩
  have : IsFiniteMeasureOnCompacts (ν.map E.symm) := Measure.IsFiniteMeasureOnCompacts.map ν E.symm
  have : (ν.map E.symm).IsOpenPosMeasure :=
    E.symm.continuous.isOpenPosMeasure_map E.symm.surjective
  exact { ‹(ν.map E.symm).IsAddLeftInvariant› with }

/-- Coordinates of a group transported to Haar measure give a single additive Haar coordinate
on a product with two vector variables. -/
theorem exists_prod_measurableEquiv {m : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] (E : (Fin m → F) ≃ₜ H)
    (hE : ∀ (du : Measure H) [du.IsHaarMeasure], (du.map E.symm).IsAddHaarMeasure)
    (α β : Type) [Fintype α] [Fintype β] :
    ∃ e : (((α → F) × (β → F)) × H) ≃ᵐ ((α ⊕ β) ⊕ Fin m → F),
      Continuous e ∧ Continuous e.symm ∧
      (∀ x y z, e ((x, y), E z) = Sum.elim (Sum.elim x y) z) ∧
      ∀ (dx : Measure (α → F)) [dx.IsAddHaarMeasure]
        (τ : Measure (β → F)) [τ.IsAddHaarMeasure]
        (du : Measure H) [du.IsHaarMeasure] [SigmaFinite du],
        ∃ dz : Measure ((α ⊕ β) ⊕ Fin m → F), dz.IsAddHaarMeasure ∧
          MeasurePreserving e ((dx.prod τ).prod du) dz := by
  let L :=
    ((ContinuousLinearEquiv.sumPiEquivProdPi F α β (fun _ => F)).symm.prodCongr
      (ContinuousLinearEquiv.refl F (Fin m → F))).trans
      (ContinuousLinearEquiv.sumPiEquivProdPi F (α ⊕ β) (Fin m) (fun _ => F)).symm
  let h : (((α → F) × (β → F)) × H) ≃ₜ ((α ⊕ β) ⊕ Fin m → F) :=
    ((Homeomorph.refl _).prodCongr E.symm).trans L.toHomeomorph
  refine ⟨h.toMeasurableEquiv, h.continuous, h.symm.continuous, fun x y z => ?_, ?_⟩
  · funext i
    rcases i with (i | i) | i
    · simp [h, L]; rfl
    · simp [h, L]; rfl
    · simp [h, L]; rfl
  · intro dx _ τ _ du _ _
    have := hE du
    have : SFinite (du.map E.symm) := inferInstance
    have : (dx.prod τ).IsAddHaarMeasure := inferInstance
    have hprod : ((dx.prod τ).prod (du.map E.symm)).IsAddHaarMeasure := inferInstance
    refine ⟨((dx.prod τ).prod (du.map E.symm)).map ⇑L, L.isAddHaarMeasure_map _, ?_⟩
    have h1 : MeasurePreserving (Prod.map id E.symm) ((dx.prod τ).prod du)
        ((dx.prod τ).prod (du.map E.symm)) :=
      ⟨measurable_id.prodMap E.symm.continuous.measurable, by
        rw [← Measure.map_prod_map _ _ measurable_id E.symm.continuous.measurable,
          Measure.map_id]⟩
    have h2 : MeasurePreserving ⇑L ((dx.prod τ).prod (du.map E.symm))
        (((dx.prod τ).prod (du.map E.symm)).map ⇑L) :=
      L.continuous.measurable.measurePreserving _
    exact h2.comp h1

open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme.Unipotent

open private Langlands.Endoscopy.Weighted.adjoint_eq_target from
  Langlands.Endoscopy.Weighted.ExponentialNaturalityProof

attribute [local instance] radicalTop radicalMeasurable

/-- Exponential coordinates on the outer radical in the given radical basis, filtered for
inverse Levi conjugation, and a single additive Haar coordinate on the product with two
vector variables. -/
theorem raoRadical : RaoRadicalStatement.{t} := by
  intro F _ _ _ _ _ I _ S R _
  let U := Dynamic.Affine.unipotentScheme R.χ
  let iU : U ⟶ R.G := Dynamic.Affine.unipotentHom R.χ
  have hU : (Dynamic.unipotent R.χ).IsRepresentedBy iU :=
    Dynamic.Affine.isRepresentedBy_unipotentHom R.χ
  have hc : IsClosedSubgroup iU := Dynamic.Affine.isClosedSubgroup_unipotentHom R.χ
  have : IsClosedImmersion iU.hom.hom.left := hc
  have : Mono iU.hom.hom := Over.mono_of_mono_left _
  have : LocallyOfFiniteType U.X.hom := by rw [← Over.w iU.hom.hom]; infer_instance
  have hUni : IsUnipotent U := dynamicUnipotentUnipotence F R.G R.χ U iU hU
  let A := AffineCoordinates.hopfAlgebra U
  have : Algebra.FiniteType F A := AffineCoordinates.algebraFiniteType U
  obtain ⟨d, M, hcomul, hcounit, hgen, hdiag, hlow⟩ :=
    Algebra.GradedHopf.exists_unitriangular_matrixCoefficients A
      (IsUnipotent.of_iso (AffineCoordinates.hopfSpecIso U) hUni)
  let K := UnitriangularCoefficients.mk (n := d) M hcomul hcounit hgen hdiag hlow
  let j := LinearEquiv.ofInjective (Lie.targetMapLinear iU F) (Lie.targetMapLinear_injective iU F)
  let c : Additive (lieKernel U F) ≃ₗ[F] (Fin R.n → F) := j.trans R.basis.equivFun
  have hv : ∀ x, Lie.targetMapLinear iU F (c.symm x) =
      (R.basis.equivFun.symm x : RationalLie.Space R.G) := fun x =>
    congrArg Subtype.val (j.apply_symm_apply (R.basis.equivFun.symm x))
  obtain ⟨E₀, hE₀, hneg, ⟨p, hp⟩, hmap, hflag⟩ := K.exists_expCoord c
  let φ := rationalPointSubgroupHomeomorph F (Dynamic.unipotent R.χ) iU hU hc
  let E : (Fin R.n → F) ≃ₜ RationalPoint.unipotent R.χ := E₀.trans φ.toHomeomorph
  have hEmul : ∀ x y, E.symm (E x * E y) = E₀.symm (E₀ x * E₀ y) := by
    intro x y
    change E₀.symm (φ.symm (φ (E₀ x) * φ (E₀ y))) = _
    rw [← map_mul, ContinuousMulEquiv.symm_apply_apply]
  refine ⟨E, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    let := Langlands.LocalGalois.localNormedField F
    let := Langlands.Endoscopy.Weighted.LocalExp.local_nonarchimedean F
    have h := (K.isLieExponential_expPoint (c.symm x)).map iU
    rw [hv, ← hE₀, rationalPoints.map_apply] at h
    exact h
  · intro x
    change φ (E₀ (-x)) = (φ (E₀ x))⁻¹
    rw [hneg, map_inv]
  · exact ⟨p, fun x y i => by rw [hEmul, hp]⟩
  · refine ⟨d, fun g => ?_⟩
    let a : rationalPoints R.G := ((g⁻¹ : RationalPoint.levi R.χ) : rationalPoints R.G)
    have he : R.χ ≫ (R.G.innerIso a).hom = R.χ :=
      Dynamic.comp_innerIso_hom_eq_of_mem_centralizer R.χ (g⁻¹).2
    let α := Dynamic.unipotentAutomorphism hU (R.G.innerIso a) he
    have hα : α.hom ≫ iU = iU ≫ (R.G.innerIso a).hom :=
      Dynamic.unipotentAutomorphism_hom_comp hU _ he
    obtain ⟨W, hW0, hWd, hW, hWA, htri⟩ := hflag α
    refine ⟨c.toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ c.symm.toLinearMap, W, ?_, ?_,
      hW0, hWd, hW, hWA, ?_⟩
    · intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hv, ← hv, LinearEquiv.symm_apply_apply, ← SimultaneousTransfer.targetMapLinear_comp_apply, hα,
        SimultaneousTransfer.targetMapLinear_comp_apply]
      change _ = adjoint R.G F (AffineWeil.sectionsCoeffEquiv F R.G a) _
      rw [Langlands.Endoscopy.Weighted.adjoint_eq_target]
    · intro x
      apply Subtype.ext
      rw [RationalPoint.leviConj_apply_coe]
      change E₀ (c (Lie.targetMapLinear α.hom F (c.symm x))) ≫ iU.hom.hom = _
      rw [← hmap α.hom x, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hα,
        Grp.comp_hom_hom, ← Category.assoc]
      change rationalPoints.map (R.G.innerIso a).hom (E₀ x ≫ iU.hom.hom) = _
      rw [rationalPoints_map_innerIso]
      rfl
    · intro i x y s t hs ht
      rw [hEmul, hEmul]
      exact htri i x y s t hs ht
  · intro α β _ _
    have : BorelSpace (rationalPoints R.G) := ⟨rfl⟩
    have hE : ∀ (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure],
        (du.map E.symm).IsAddHaarMeasure := by
      intro du _
      obtain ⟨W, hW0, hWd, hW, -, htri⟩ := hflag (Iso.refl U)
      exact isAddHaarMeasure_map_symm_of_filtered du W d hW0 hWd hW E
        (fun i a b s t hs ht => by rw [hEmul, hEmul]; exact htri i a b s t hs ht)
    exact exists_prod_measurableEquiv E hE α β

end Measure

end Langlands.Endoscopy.Weighted.Unramified
