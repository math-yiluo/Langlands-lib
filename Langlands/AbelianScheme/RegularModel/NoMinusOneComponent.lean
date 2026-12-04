import Langlands.AbelianScheme.RegularModel.NoMinusOneComponentStatement
import Langlands.AbelianScheme.RegularModel.ExceptionalCurveRecognition
import Langlands.AbelianScheme.RegularModel.DvrRegularModelAmple
import Langlands.AbelianScheme.RegularModel.SteinChartRegularity
import Langlands.AbelianScheme.RegularModel.VerticalCurveContraction

/-! # Minimal regular models have no numerical exceptional components -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

attribute [-instance] AlgebraicGeometry.Scheme.Modules.monoidalCategory
  AlgebraicGeometry.Scheme.Modules.symmetricCategory AlgebraicGeometry.Scheme.Modules.monoidalClosed
  Langlands.Scheme.Modules.tensorMonoidalCategory Langlands.Scheme.Modules.tensorSymmetricCategory

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- Every point of the spectrum of the residue field maps to the closed point. -/
private theorem specAlgebraMap_residueField_apply {R : Type u} [CommRing R] [IsLocalRing R]
    (t : Spec (.of (IsLocalRing.ResidueField R))) :
    Spec.algebraMap R (IsLocalRing.ResidueField R) t = IsLocalRing.closedPoint R := by
  apply PrimeSpectrum.ext
  change t.asIdeal.comap (IsLocalRing.residue R) = IsLocalRing.maximalIdeal R
  have : t.asIdeal.IsPrime := t.isPrime
  rw [Ideal.eq_bot_of_prime t.asIdeal, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]

/-- **No numerical exceptional components.** In a relatively minimal regular
proper model of a smooth proper geometrically connected curve over a discrete
valuation ring, no integral vertical effective Cartier curve of genus zero has
self-intersection equal to minus its constant-field degree. -/
theorem minimalRegularModelNoMinusOneComponent :
    MinimalRegularModelNoMinusOneComponentStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c x i hc hm E j p hEint hj hJ hpj hE k _ _ hg hd
  classical
  have hX := hm.1
  have : IsRegular X := hX.1
  have : IsProper x := hX.2.1
  have : IsIntegral X := isIntegral_of_regularProperCurveModel hc hX
  have : IsProper p := by
    have : IsProper (p ≫ Spec.algebraMap R k) := hpj ▸ (inferInstance : IsProper (j ≫ x))
    exact IsProper.of_comp p (Spec.algebraMap R k)
  obtain ⟨P⟩ := exists_projectiveLine_conormal_of_numerical p j hJ hE.le hg hd
  let κ := P.constants
  let := P.field
  let J := j.ker
  let ψ : E ≅ J.subscheme := asIso j.toImage
  have hψ : ψ.hom ≫ J.subschemeι = j := j.toImage_imageι
  have hinvj : ψ.inv ≫ j = J.subschemeι := by rw [← hψ, Iso.inv_hom_id_assoc]
  let : E.Over (Spec (.of κ)) := ⟨P.base⟩
  let : J.subscheme.Over (Spec (.of κ)) := ⟨ψ.inv ≫ P.base⟩
  have : ψ.inv.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : Nonempty J.subscheme := ⟨ψ.hom (Classical.arbitrary E)⟩
  have : IsIntegral J.subscheme := isIntegral_of_isOpenImmersion ψ.inv
  have hdimJ : topologicalKrullDim J.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ ψ.hom.homeomorph.isHomeomorph).symm.trans hE
  have : Nontrivial J.subscheme := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : DiscreteTopology J.subscheme := inferInstance
    have h0 := topologicalKrullDim_zero_of_discreteTopology J.subscheme
    rw [hdimJ] at h0
    exact absurd h0 (by decide)
  have : IsProper P.base := P.proper
  have : IsProper (E ↘ Spec (.of κ)) := P.proper
  have : IsProper (J.subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (IsProper (ψ.inv ≫ P.base))
  have : SmoothOfRelativeDimension 1 P.base := by
    rw [← P.over_constants]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      (P.projectiveLineIso.hom ≫ ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ)))
  have : SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (ψ.inv ≫ P.base))
  have : Scheme.GlobalSectionsBijective κ E := P.globalSectionsBijective
  have : Scheme.GlobalSectionsBijective κ J.subscheme := globalSectionsBijective_of_isIso ψ.inv
  have hgJ : J.subscheme.arithmeticGenus κ = 0 :=
    (arithmeticGenus_eq_of_isIso ψ.inv).trans P.genus_zero
  have := hJ.isInvertible_dual_toModules
  have hNJ : ((pullback J.subschemeι).obj J.toModulesᵛ).degree κ = -1 := by
    let e : (pullback J.subschemeι).obj J.toModulesᵛ ≅
        (pullback ψ.inv).obj ((pullback j).obj J.toModulesᵛ) :=
      (pullbackCongr hinvj.symm).app _ ≪≫ ((pullbackComp ψ.inv j).app _).symm
    rw [degree_congr κ e, degree_pullback_of_isIso ψ.inv]
    exact P.normal_degree
  have hvertJ (a : J.subscheme) : x (J.subschemeι a) = IsLocalRing.closedPoint R := by
    rw [← hinvj, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply j x, ← hpj,
      Scheme.Hom.comp_apply]
    exact specAlgebraMap_residueField_apply _
  have hη : x (genericPoint X) ≠ IsLocalRing.closedPoint R := by
    let g := Spec.algebraMap R K
    have := hc.2.2
    have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
    have : IsOpenImmersion g :=
      Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
    have : IsOpenImmersion i :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hX.2.2.2.flip inferInstance
    obtain ⟨a, ha⟩ : genericPoint X ∈ Set.range i :=
      ((genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
        ⟨_, trivial, Classical.arbitrary C, rfl⟩
    have hgen : x (genericPoint X) = g (c a) := by
      rw [← ha]
      exact congrArg (fun h : C ⟶ Spec (.of R) ↦ h a) hX.2.2.2.w
    have h : g (c a) = (⟨⊥, inferInstance⟩ : PrimeSpectrum R) := by
      apply PrimeSpectrum.ext
      change (c a).asIdeal.comap (algebraMap R K) = ⊥
      have : (c a).asIdeal.IsPrime := (c a).isPrime
      rw [Ideal.eq_bot_of_prime (c a).asIdeal,
        Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
    rw [hgen, h]
    exact Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry.bot_ne_closedPoint
  obtain ⟨A₀, hA₀⟩ := exists_veryAmple_regularProperCurveModel hc hX
  obtain ⟨d⟩ := nonempty_verticalCurveContraction_of_firstKind x hη J hJ hdimJ.le hgJ hNJ
    hvertJ A₀ hA₀
  exact d.false_of_isMinimalRegularModel (ψ.inv ≫ p)
    (by rw [Category.assoc, hpj, ← Category.assoc, hinvj]) hdimJ hm

end Langlands.AbelianScheme
