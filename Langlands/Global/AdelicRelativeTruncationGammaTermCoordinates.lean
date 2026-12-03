import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicIntrinsicParabolicHalfModulus
import Langlands.Global.AdelicRelativeSplitIntegral

/-! # Relative Iwasawa coordinates on `P(F) \ G(𝔸)¹`

For a standard parabolic subgroup `P = P_J` of a standard parabolic family and an Iwasawa compact
subgroup `K` for the minimal parabolic, integrals of left `P(F)`-invariant functions over
`P(F) \ G(𝔸)¹` are integrals in the relative split Iwasawa coordinates `(n, b, m, k)`
(`integral_parabolicQuotient_eq_shellCoordinates`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus AdelicSubgroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local instance coordinatesClosedImmersion : IsClosedImmersion (fam.p J).hom.hom.left :=
  fam.isClosedImmersion_p J
local instance coordinatesLeviAffineHom : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
local instance coordinatesMultiplication : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
      ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
    (fam.isUnipotentRadical J)

/-- The relative split Iwasawa coordinates `((n, (b, m)), k) ↦ n b m k` in `G(𝔸)¹`. -/
def shellGroupCoordinates :
    (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) ×
      (relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J) × normOneSubgroup F (fam.M J))) ×
        K → normOneSubgroup F G :=
  normOneRelativeParabolicGroupCoordinates (fam.p J) (fam.iU J) (fam.l J)
    (fam.isUnipotentRadical J) (fam.a J) (fam.isCompatible J).levi.isConnectedReductive
    (fam.isCompatible J).splitComponent hK.isCompact

/-- **Integration over `P(F) \ G(𝔸)¹` in relative split Iwasawa coordinates.** There is a Haar
measure `da` on the relative positive split component `B`, the image of a positive multiple of
Lebesgue measure under the coroot coordinates `relativeSplitCoordinatesEquiv`, such that for every
measurable left
`P(F)`-invariant function `f` on `G(𝔸)¹` that is integrable on `P(F) \ G(𝔸)¹`, the function
`((n, (b, m)), k) ↦ f(n b m k)` is integrable for the coordinate measure
`characteristicShellCoordinateMeasure` (the normalized Haar measure on a fundamental domain of
`N(F)` in `N(𝔸)`, `da` with the modular density, Haar measure on a fundamental domain of `M(F)` in
`M(𝔸)¹`, and the Haar probability of `K`), with the same integral. -/
theorem integral_parabolicQuotient_eq_shellCoordinates :
    ∃ da : Measure (relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)),
      da.IsHaarMeasure ∧ SigmaFinite da ∧
      (∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving (fam.relativeSplitCoordinatesEquiv J).symm
        (c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))) da) ∧
      ∀ f : normOneSubgroup F G → ℂ, Measurable f →
        (∀ (r : parabolicRationalNormOneSubgroup (fam.p J)) (x : normOneSubgroup F G),
          f ((r : normOneSubgroup F G) * x) = f x) →
        Integrable (fun x : LeftCosetSpace (parabolicRationalNormOneSubgroup (fam.p J)) => f x.out)
          (LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _)) →
        Integrable (fun z => f (fam.shellGroupCoordinates J hK z))
            (fam.characteristicShellCoordinateMeasure J hK
              (normalizedHaarMeasure F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))) da) ∧
          ∫ x, f x.out ∂(LeftCosetSpace.haarQuotientMeasure _
              (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))) =
            ∫ z, f (fam.shellGroupCoordinates J hK z)
              ∂(fam.characteristicShellCoordinateMeasure J hK
                (normalizedHaarMeasure F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))) da) := by
  obtain ⟨da, hda, hsf, c, hc, hchart, -, hshell⟩ := fam.relativeCorootIwasawaMeasure J hK
  refine ⟨da, hda, hsf, ⟨c, hc, hchart⟩, fun f hfm hf hint => ?_⟩
  let Γ := parabolicRationalNormOneSubgroup (F := F) (fam.p J)
  have hcomp : (fun x : LeftCosetSpace Γ => f x.out) ∘ fam.characteristicShellCoordinates J hK =
      fun z => f (fam.shellGroupCoordinates J hK z) := by
    funext z
    exact LeftCosetSpace.out_mk_of_invariant Γ f (fun r hr => hf ⟨r, hr⟩)
      (fam.shellGroupCoordinates J hK z)
  have hpm : Measurable (fun x : LeftCosetSpace Γ => f x.out) := by
    rw [RankinSelbergGlobal.Unfolding.out_eq_lift Γ f hf]
    exact measurable_from_quotient.mpr hfm
  constructor
  · rw [← hcomp]
    exact (hshell.integrable_comp hpm.aestronglyMeasurable).mpr hint
  · rw [← hcomp, ← hshell.map_eq]
    exact integral_map hshell.measurable.aemeasurable (by
      rw [hshell.map_eq]
      exact hpm.aestronglyMeasurable)

section Reorder

variable {N B M K : Type*} [MeasurableSpace N] [MeasurableSpace B] [MeasurableSpace M]
  [MeasurableSpace K]

/-- The measurable equivalence `((n, (b, m)), k) ↦ ((m, k), (b, n))`. -/
def shellReorder : (N × (B × M)) × K ≃ᵐ (M × K) × (B × N) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl N) MeasurableEquiv.prodAssoc).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodComm.trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm))))

@[simp] theorem shellReorder_apply (z : (N × (B × M)) × K) :
    shellReorder z = ((z.1.2.2, z.2), (z.1.2.1, z.1.1)) := rfl

/-- The reordering of the coordinates preserves the product measures. -/
theorem measurePreserving_shellReorder (dn : Measure N) (db : Measure B) (dm : Measure M)
    (dk : Measure K) [SFinite dn] [SFinite db] [SFinite dm] [SFinite dk] :
    MeasurePreserving (shellReorder (N := N) (B := B) (M := M) (K := K))
      ((dn.prod (db.prod dm)).prod dk) ((dm.prod dk).prod (db.prod dn)) := by
  have h1 := measurePreserving_prodAssoc dn (db.prod dm) dk
  have h2 := (MeasurePreserving.id dn).prod (measurePreserving_prodAssoc db dm dk)
  have h3 := (measurePreserving_prodAssoc dn db (dm.prod dk)).symm MeasurableEquiv.prodAssoc
  have h4 : MeasurePreserving Prod.swap ((dn.prod db).prod (dm.prod dk))
      ((dm.prod dk).prod (dn.prod db)) := Measure.measurePreserving_swap
  have h5 := (MeasurePreserving.id (dm.prod dk)).prod
    (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (dn.prod db) (db.prod dn))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- **Iterated integration in reordered coordinates.** For an integrable function on
`(N × (B × M)) × K`, the integral is the integral over `(m, k)` of the integral over `(b, n)`. -/
theorem integral_eq_integral_shellReorder (dn : Measure N) (db : Measure B) (dm : Measure M)
    (dk : Measure K) [SFinite dn] [SFinite db] [SFinite dm] [SFinite dk]
    {Φ : (N × (B × M)) × K → ℂ} (hΦ : Integrable Φ ((dn.prod (db.prod dm)).prod dk)) :
    Integrable (fun w : (M × K) × (B × N) => Φ ((w.2.2, (w.2.1, w.1.1)), w.1.2))
        ((dm.prod dk).prod (db.prod dn)) ∧
      ∫ z, Φ z ∂((dn.prod (db.prod dm)).prod dk) =
        ∫ q, ∫ p, Φ ((p.2, (p.1, q.1)), q.2) ∂(db.prod dn) ∂(dm.prod dk) := by
  have he := measurePreserving_shellReorder dn db dm dk
  let Ψ : (M × K) × (B × N) → ℂ := fun w => Φ ((w.2.2, (w.2.1, w.1.1)), w.1.2)
  have hΨ : Ψ ∘ shellReorder = Φ := rfl
  have hint : Integrable Ψ ((dm.prod dk).prod (db.prod dn)) :=
    (he.integrable_comp_emb shellReorder.measurableEmbedding).mp hΦ
  exact ⟨hint, (he.integral_comp' Ψ).trans (integral_prod Ψ hint)⟩

end Reorder

/-- **The split-component integral in coroot coordinates.** If the coroot coordinates carry a
positive multiple `c` of Lebesgue measure to `da`, then integrating against `da` with the modular
density is `c` times the Lebesgue integral in coroot coordinates against
`relativeSplitCoordinateDensity`. -/
theorem integral_relativePositive_eq_coroot
    (da : Measure (relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J))) {c : ℝ≥0}
    (hchart : MeasurePreserving (fam.relativeSplitCoordinatesEquiv J).symm
      (c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))) da)
    (g : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J) → ℂ) :
    ∫ b, g b ∂(da.withDensity (relativePositiveDensity (fam.p J) (fam.l J) (fam.a J))) =
      (c : ℝ) * ∫ x, (fam.relativeSplitCoordinateDensity J x).toReal *
        g ((fam.relativeSplitCoordinatesEquiv J).symm x) := by
  have hδ : Measurable (relativePositiveDensity (fam.p J) (fam.l J) (fam.a J)) :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus (fam.l J)).measurable.comp
      ((positivePointMap F (fam.M J) (fam.A J) (fam.a J)).continuous.measurable.comp
        measurable_subtype_coe))
  have hW := measurePreserving_withDensity_comp hchart hδ
  let e := (fam.relativeSplitCoordinatesEquiv J).symm.toMeasurableEquiv
  have hW' : MeasurePreserving e
      ((c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))).withDensity
        (fam.relativeSplitCoordinateDensity J))
      (da.withDensity (relativePositiveDensity (fam.p J) (fam.l J) (fam.a J))) := hW
  rw [← hW'.integral_comp' g,
    integral_withDensity_eq_integral_toReal_smul (fam.measurable_relativeSplitCoordinateDensity J)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  simp only [Complex.real_smul]
  rfl

section IntrinsicRadical

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

set_option quotPrecheck false in
local notation "Mq" => fam.M Q
set_option quotPrecheck false in
local notation "jq" => (fam.l Q ≫ fam.p Q)
set_option quotPrecheck false in
local notation "lowq" => fam.intrinsicStandardFamily Q
set_option quotPrecheck false in
local notation "Lq" => fam.intrinsicStandardIndex Q I hIQ
set_option quotPrecheck false in
local notation "radq" => SubgroupFunctor.range ((lowq).iU Lq ≫ (lowq).p Lq)

private local instance intrinsicRadicalLeviAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance intrinsicRadicalClosed' :
    IsClosed (AdelicSubgroupPoints.adelicPoints F (fam.M Q)
      (SubgroupFunctor.range ((fam.intrinsicStandardFamily Q).iU (fam.intrinsicStandardIndex Q I hIQ) ≫
        (fam.intrinsicStandardFamily Q).p (fam.intrinsicStandardIndex Q I hIQ))) :
          Set (AdelicGroupPoints F (fam.M Q))) :=
  isClosed_adelicPoints_range F (fam.M Q) ((fam.intrinsicStandardFamily Q).iU
    (fam.intrinsicStandardIndex Q I hIQ) ≫ (fam.intrinsicStandardFamily Q).p
      (fam.intrinsicStandardIndex Q I hIQ))

include hIQ in
/-- **The constant term along `I ≤ Q` as an integral over a fundamental domain of the intrinsic
radical.** For a continuous function `f` on `G(𝔸)` left invariant under `P_Q(F)` and under
`U_Q(𝔸)`, `f_I(g)` is the integral of `n ↦ f(n g)` over a fundamental domain of `U_{I,Q}(F)` in
`U_{I,Q}(𝔸)`, `U_{I,Q}` the unipotent radical of the parabolic `I ∩ M_Q` of `M_Q`, for the
normalized Haar measure. -/
theorem setIntegral_intrinsicRadical_eq_constantTerm {f : AdelicGroupPoints F G → ℂ}
    (hc : Continuous f) (hrat : ∀ r ∈ rationalImage F (fam.p Q), ∀ g, f (r * g) = f g)
    (hrad : ∀ n ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)),
      ∀ g, f (n * g) = f g) (g : AdelicGroupPoints F G) :
    ∫ n in LeftCosetSpace.fundamentalDomain (AdelicSubgroupPoints.rationalSubgroup F Mq radq)
        (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F Mq radq),
      f (map F Mq G jq (n : AdelicGroupPoints F Mq) * g)
        ∂(AdelicSubgroupPoints.normalizedHaarMeasure F Mq radq) =
      fam.constantTerm I f g := by
  have hΓi : ∀ (r : AdelicSubgroupPoints.rationalSubgroup F G
      (SubgroupFunctor.range (fam.iU I ≫ fam.p I))) (g : AdelicGroupPoints F G),
      f (r.val.val * g) = f g := by
    intro r g
    apply hrat
    have h1 : (r.val : AdelicGroupPoints F G) ∈ rationalImage F (fam.iU I ≫ fam.p I) :=
      (mem_rationalSubgroup_range_iff _ r.val).mp r.2
    exact rationalImage_le_of_range_le _ _
      ((SubgroupFunctor.range_comp_le _ _).trans ((fam.le_iff_range_le I Q).mp hIQ)) h1
  rw [fam.intrinsicRadicalConstantTerm hIQ f hc hΓi (fun n g => hrad n.val n.2 g) g,
    EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure]
  have hcont : Continuous (fun n : AdelicSubgroupPoints.adelicPoints F Mq radq =>
      f (map F Mq G jq (n : AdelicGroupPoints F Mq) * g)) :=
    hc.comp (((map F Mq G jq).continuous.comp continuous_subtype_val).mul continuous_const)
  have hinv : ∀ (u : AdelicSubgroupPoints.rationalSubgroup F Mq radq)
      (n : AdelicSubgroupPoints.adelicPoints F Mq radq),
      f (map F Mq G jq (((u : AdelicSubgroupPoints.adelicPoints F Mq radq) * n :
        AdelicSubgroupPoints.adelicPoints F Mq radq) : AdelicGroupPoints F Mq) * g) =
        f (map F Mq G jq (n : AdelicGroupPoints F Mq) * g) := by
    intro u n
    obtain ⟨y, hy⟩ := (mem_rationalSubgroup_range_iff _ u.val).mp u.2
    have hmem : map F Mq G jq ((u.val : AdelicGroupPoints F Mq)) ∈ rationalImage F (fam.p Q) := by
      rw [← hy]
      change map F Mq G jq (map F ((lowq).U Lq) Mq ((lowq).iU Lq ≫ (lowq).p Lq)
        (rational F ((lowq).U Lq) y)) ∈ _
      rw [← map_comp_apply_of_hom]
      exact rationalImage_comp_le (fam.l Q) (fam.p Q)
        (rationalImage_comp_le ((lowq).iU Lq ≫ (lowq).p Lq) jq ⟨y, rfl⟩)
    rw [Subgroup.coe_mul, map_mul, mul_assoc]
    exact hrat _ hmem _
  exact (RankinSelbergGlobal.Unfolding.integral_out_eq _ hcont.measurable hinv _ _).symm

include hIQ in
/-- **Relative split points lie in the ambient positive split component.** The image in `G(𝔸)` of
a point `b` of the relative positive split component of the parabolic `I ∩ M_Q` of `M_Q` is the
image of a point of the positive split component `A_I` of `P_I`. -/
theorem exists_positiveSplitComponent_of_relativePositive
    (b : relativePositiveSubgroup ((lowq).l Lq ≫ (lowq).p Lq) ((lowq).a Lq)) :
    ∃ a ∈ fam.positiveSplitComponent I,
      map F Mq G jq (map F ((lowq).M Lq) Mq ((lowq).l Lq ≫ (lowq).p Lq)
        (positivePointMap F ((lowq).M Lq) ((lowq).A Lq) ((lowq).a Lq) b.val)) =
        map F (fam.P I) G (fam.p I) a := by
  let t := b.val
  let a' : AdelicGroupPoints F ((lowq).P Lq) :=
    map F ((lowq).A Lq).toGrp ((lowq).P Lq) ((lowq).a Lq ≫ (lowq).l Lq) t.val
  have ha' : a' ∈ (lowq).positiveSplitComponent Lq := ⟨t.val, t.2, rfl⟩
  refine ⟨map F ((lowq).P Lq) (fam.P I) (fam.intrinsicNestedParabolicHom hIQ) a',
    fam.intrinsicNestedParabolicHom_positive hIQ ha', ?_⟩
  have hR : map F (fam.P I) G (fam.p I)
      (map F ((lowq).P Lq) (fam.P I) (fam.intrinsicNestedParabolicHom hIQ) a') =
      map F ((lowq).P Lq) G ((lowq).p Lq ≫ jq) a' := by
    rw [← map_comp_apply_of_hom, fam.intrinsicNestedParabolicHom_comp hIQ]
  rw [hR, positivePointMap_apply]
  simp only [a', ← map_comp_apply_of_hom, Category.assoc]
  rfl

include hIQ in
/-- The intrinsic radical `U_{I,Q}` of the parabolic `I ∩ M_Q` of `M_Q` maps into the unipotent
radical `U_I` of `P_I`. -/
theorem map_intrinsicRadical_mem (n : AdelicSubgroupPoints.adelicPoints F Mq radq) :
    map F Mq G jq (n : AdelicGroupPoints F Mq) ∈
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I)) := by
  obtain ⟨f, hf, -⟩ := fam.exists_intrinsicRadicalProduct hIQ
  have h := (f (1, n)).2
  rw [hf] at h
  simpa using h

include hIQ in
/-- **The modular density on the relative split component.** For a point `b` of the relative
positive split component of `I ∩ M_Q`, with split point `z` in the intrinsic parabolic, the density
`δ(b)` of the relative Iwasawa coordinates is `|δ_{P_I}(x)|^{-1}` for the image `x` of `z` in `P_I`,
i.e. the inverse square of the absolute value of the half-modulus of `P_I`. -/
theorem relativePositiveDensity_toReal_eq
    (b : relativePositiveSubgroup ((lowq).l Lq ≫ (lowq).p Lq) ((lowq).a Lq)) :
    (relativePositiveDensity ((lowq).p Lq) ((lowq).l Lq) ((lowq).a Lq) b).toReal =
      (‖fam.halfModulus I (map F ((lowq).P Lq) (fam.P I) (fam.intrinsicNestedParabolicHom hIQ)
        ((lowq).relativeParabolicSplitPoint Lq b))‖ ^ 2)⁻¹ := by
  set z := (lowq).relativeParabolicSplitPoint Lq b with hz
  have h1 : (relativePositiveDensity ((lowq).p Lq) ((lowq).l Lq) ((lowq).a Lq) b).toReal =
      ‖parameterPower F ((lowq).P Lq) (-modulusParameter F ((lowq).P Lq)) z‖ := by
    unfold relativePositiveDensity inverseModulus
    rw [ENNReal.toReal_ofReal (norm_nonneg _)]
    rfl
  have h2 : ‖parameterPower F ((lowq).P Lq) (-modulusParameter F ((lowq).P Lq)) z‖ *
      ‖(lowq).halfModulus Lq z‖ ^ 2 = 1 := by
    unfold halfModulus
    rw [sq, ← mul_assoc, ← norm_mul, ← norm_mul, ← InducedInnerProductIntegrable.parameterPower_add,
      ← InducedInnerProductIntegrable.parameterPower_add,
      InducedInnerProductIntegrable.neg_modulus_add_half_add_half,
      InducedInnerProductIntegrable.parameterPower_zero, norm_one]
  have hw : map F ((lowq).M Lq) Mq ((lowq).l Lq ≫ (lowq).p Lq)
      (positivePointMap F ((lowq).M Lq) ((lowq).A Lq) ((lowq).a Lq) b.val) ∈
        normOneSubgroup F Mq := b.2
  have hzw : map F ((lowq).P Lq) Mq ((lowq).p Lq) z =
      map F ((lowq).M Lq) Mq ((lowq).l Lq ≫ (lowq).p Lq)
        (positivePointMap F ((lowq).M Lq) ((lowq).A Lq) ((lowq).a Lq) b.val) := by
    rw [hz, relativeParabolicSplitPoint, ← map_comp_apply_of_hom]
  have hnest := fam.nestedIntrinsicHalfModulus hIQ
    (map F ((lowq).P Lq) (fam.P I) (fam.intrinsicNestedParabolicHom hIQ) z)
    (map F Mq (fam.P Q) (fam.l Q) (map F ((lowq).P Lq) Mq ((lowq).p Lq) z)) z
    (by rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      fam.intrinsicNestedParabolicHom_comp hIQ])
    (by rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      fam.intrinsicNestedParabolicHom_comp hIQ])
  have hQ : fam.halfModulus Q (map F Mq (fam.P Q) (fam.l Q)
      (map F ((lowq).P Lq) Mq ((lowq).p Lq) z)) = 1 := by
    rw [hzw]
    exact InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ (fam.l Q) hw
  rw [h1, hnest, hQ, one_mul]
  exact eq_inv_of_mul_eq_one_left h2

end IntrinsicRadical

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme AdelicGroupPoints RealTorusSpace ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "U[" SQ "," SR "," h "]" => SubgroupFunctor.range
  (((𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)).iU
      ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h) ≫
    ((𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)).p
      ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h))

/-- **The integral over the intrinsic radical.** For `R ⊆ Q`, continuous functions `φ`, `ψ` on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` and `z ∈ G(𝔸)`, the integral over a fundamental domain of `U_{R,Q}(F)` in
`U_{R,Q}(𝔸)` of `n ↦ Λ^{T,R} φ(n z) Γ'^Q_R(H_0(n z) − T, X) conj(ψ(n z))` is
`Λ^{T,R} φ(z) Γ'^Q_R(H_0(z) − T, X) conj(ψ_R(z))`. -/
theorem setIntegral_intrinsicRadical_gammaTerm [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ]) (Tp X : V T)
    {φ ψ : Points → ℂ} (hφc : Continuous φ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ) (hψc : Continuous ψ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ) (z : Points) :
    ∫ n in LeftCosetSpace.fundamentalDomain
        (AdelicSubgroupPoints.rationalSubgroup F M[SQ] U[SQ, SR, hle])
        (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F M[SQ] U[SQ, SR, hle]),
      relativeTruncation hG hi D hK hρ SR Tp φ
          (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ]) * z) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ]) * z) - Tp) X : ℂ) *
        (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ]) * z))
      ∂(AdelicSubgroupPoints.normalizedHaarMeasure F M[SQ] U[SQ, SR, hle]) =
      relativeTruncation hG hi D hK hρ SR Tp φ z *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X : ℂ) *
        (starRingEnd ℂ) ((𝓕).constantTerm Q[SR] ψ z) := by
  have hn (n : AdelicSubgroupPoints.adelicPoints F M[SQ] U[SQ, SR, hle]) :
      relativeTruncation hG hi D hK hρ SR Tp φ
          (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ]) * z) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK hρ (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ]) * z) - Tp) X : ℂ) =
      relativeTruncation hG hi D hK hρ SR Tp φ z *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ z - Tp) X : ℂ) := by
    have hu := (𝓕).map_intrinsicRadical_mem hle n
    rw [relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφinv ⟨_, hu⟩ z,
      height_familyRadical_mul hG hi hν hK hρ ⟨_, hu⟩ z]
  simp_rw [hn]
  rw [integral_const_mul, integral_conj]
  congr 2
  refine (𝓕).setIntegral_intrinsicRadical_eq_constantTerm hle hψc (fun r hr g => ?_)
    (fun n hn g => ?_) z
  · exact hψinv r ((𝓕).rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hr) g
  · apply hψinv
    apply Subgroup.mem_sup_left
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hn
    exact ⟨v, by simpa [map_apply] using hv⟩

end Langlands.Global.ArthurTruncation
