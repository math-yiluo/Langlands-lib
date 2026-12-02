import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicModulusParameterIsomorphism

/-! # Transport of square-integrable inducing data along presentation isomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G P P' M M' U U' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine P'.X.left] [LocallyOfFiniteType P'.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine M'.X.left] [LocallyOfFiniteType M'.X.hom]

local notation "Points" => AdelicGroupPoints F G

/-- Compatible changes of the parabolic and Levi models preserve the
square-integrable inducing condition for the same compact. -/
def SquareIntegrablePresentationTransportStatement
    (p : P ⟶ G) (p' : P' ⟶ G) (iU : U ⟶ P) (iU' : U' ⟶ P')
    (l : M ⟶ P) (l' : M' ⟶ P') : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  ∀ (eP : P' ≅ P) (eM : M' ≅ M),
    p' = eP.hom ≫ p → l' ≫ eP.hom = eM.hom ≫ l →
    SubgroupFunctor.range (iU' ≫ p') = SubgroupFunctor.range (iU ≫ p) →
    ∀ (K : Subgroup Points) (hK : IsCompact (K : Set Points)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : Points → ℂ),
      IsSquareIntegrableInducedForm K hK rho hsmooth hcalc p iU l φ →
      IsSquareIntegrableInducedForm K hK rho hsmooth hcalc p' iU' l' φ

set_option maxHeartbeats 2400000 in
theorem squareIntegrablePresentationTransport
    (p : P ⟶ G) (p' : P' ⟶ G) (iU : U ⟶ P) (iU' : U' ⟶ P')
    (l : M ⟶ P) (l' : M' ⟶ P') :
    SquareIntegrablePresentationTransportStatement p p' iU iU' l l' := by
  intro eP eM hp hl hU K hK N d rho hsmooth hcalc φ hφ
  have hComp : l' ≫ p' = eM.hom ≫ l ≫ p := by rw [hp, ← Category.assoc, hl, Category.assoc]
  have hM : SubgroupFunctor.range (l' ≫ p') = SubgroupFunctor.range (l ≫ p) := by
    rw [hComp]
    ext T x
    constructor
    · rintro ⟨y, rfl⟩
      change T ⟶ M'.X at y
      refine ⟨y ≫ eM.hom.hom.hom, ?_⟩
      change (y ≫ eM.hom.hom.hom) ≫ (l ≫ p).hom.hom = y ≫ (eM.hom ≫ l ≫ p).hom.hom
      simp only [Grp.comp_hom_hom, Category.assoc]
    · rintro ⟨y, rfl⟩
      change T ⟶ M.X at y
      refine ⟨y ≫ eM.inv.hom.hom, ?_⟩
      change (y ≫ eM.inv.hom.hom) ≫ (eM.hom ≫ l ≫ p).hom.hom = y ≫ (l ≫ p).hom.hom
      have he : eM.inv.hom.hom ≫ eM.hom.hom.hom = 𝟙 M.X := by
        rw [← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom]
      simp only [Grp.comp_hom_hom, Category.assoc, reassoc_of% he]
  have hauto : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p' iU' l')
      (K.comap (ofInfinite F G).toMonoidHom) rho φ := by
    rw [parabolicQuotientSubgroup_eq_of_range_eq hU hM]
    exact hφ.1
  let mMap := map F M' M eM.hom
  let pMap := map F P' P eP.hom
  have hMap (m : AdelicGroupPoints F M') :
      map F M P l (mMap m) = pMap (map F M' P' l' m) := by
    dsimp only [mMap, pMap]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hl]
  have hMapG (w : AdelicGroupPoints F P') :
      map F P G p (pMap w) = map F P' G p' w := by
    dsimp only [pMap]
    rw [← map_comp_apply_of_hom, hp]
  have hHalf := (modulusParameterIsomorphism eP).2
  have heq : IsSplitComponentEquivariant p' l' φ := by
    intro a ha g
    have hw := hφ.2.1 (mMap a) (map_mem_canonicalSubgroup eM ha) g
    rw [hMap, hMapG, ← parameterPower_pullback, hHalf] at hw
    exact hw
  refine ⟨hauto, heq, ?_⟩
  let compactMeasure := compactHaarProbability F G K hK
  let measureOld := compactMeasure.prod (canonicalMeasure F M)
  let measureNew := compactMeasure.prod (canonicalMeasure F M')
  let V (z : K × CanonicalQuotient F M) : ℝ :=
    ‖normalizedLeviValue p l φ z.2.out z.1.val‖ ^ 2
  let V' (z : K × CanonicalQuotient F M') : ℝ :=
    ‖normalizedLeviValue p' l' φ z.2.out z.1.val‖ ^ 2
  have hV : Integrable V measureOld := by
    simpa only [V, measureOld, compactMeasure, sq_norm_normalizedLeviValue] using hφ.2.2
  obtain ⟨s, -, hs⟩ := map_canonicalMeasure (F := F) eM
  let : SFinite (canonicalMeasure F M) :=
    inferInstanceAs (SFinite (Measure.map _ (normOneRationalQuotientHaarMeasure F M)))
  let : SFinite (canonicalMeasure F M') :=
    inferInstanceAs (SFinite (Measure.map _ (normOneRationalQuotientHaarMeasure F M')))
  let move := Prod.map (id : K → K) (canonicalQuotientMap eM)
  have hm : MeasurePreserving move measureNew ((s : ℝ≥0∞) • measureOld) := by
    refine ⟨measurable_id.prodMap (measurable_canonicalQuotientMap eM), ?_⟩
    change Measure.map (Prod.map id (canonicalQuotientMap eM)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_canonicalQuotientMap eM),
      Measure.map_id, hs, Measure.prod_smul_right]
  have hpoint (z : K × CanonicalQuotient F M') : V (move z) = V' z := by
    have hQ : (move z).2 = LeftCosetSpace.mk (canonicalRationalSubgroup F M) (mMap z.2.out) := by
      exact congrArg (canonicalQuotientMap eM) (Quotient.out_eq z.2).symm
    have hval : normalizedLeviValue p l φ (mMap z.2.out) z.1.val =
        normalizedLeviValue p' l' φ z.2.out z.1.val := by
      unfold normalizedLeviValue
      rw [hMap, hMapG, ← parameterPower_pullback, map_neg, hHalf]
    change ‖normalizedLeviValue p l φ (move z).2.out z.1.val‖ ^ 2 = _
    rw [hQ, LeftCosetSpace.out_mk_of_invariant _
      (fun m => normalizedLeviValue p l φ m z.1.val)
      (normalizedLeviValue_invariant p l hφ.1.1 hφ.2.1 _), hval]
  have hi : Integrable V' measureNew :=
    (hm.integrable_comp_of_integrable (hV.smul_measure ENNReal.coe_ne_top)).congr
      (Filter.Eventually.of_forall hpoint)
  simpa only [V', measureNew, compactMeasure, sq_norm_normalizedLeviValue] using hi

end Langlands.Global
