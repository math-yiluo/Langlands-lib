import Langlands.Endoscopy.Weighted.LeviIwasawa
import Langlands.Analysis.Local.CompactFactorizationIntegral
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.GroupScheme.IntegralModel.DynamicParabolic
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.Dynamic.NestedDecomposition
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.BruhatTits.IntegralModels.IntegralRootCentralizerGeneration
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-!
# The quotient Iwasawa formula through the Levi of an integral cocharacter

This file proves `LeviIwasawaStatement` (Waldspurger, Math. Ann. 343 (2009), §4.4): for a
hyperspecial integral model of a connected reductive group over a nonarchimedean local field,
`dg = dl du dk` along the parabolic of a cocharacter of the model, in quotient form.

* `levi_unipotent_integral`: if `ι l * u` is integral, with `l` in the Levi and `u` in the
  unipotent radical, then both factors are integral.
* `levi_unipotent_integral_factor`: the Iwasawa decomposition `G(F) = L(F) U(F) K`.
* `lintegral_eq_lintegral_levi_unipotent_compact`: the abstract formula `dg = dl du dk`.
* `lintegral_quotient_eq_of_fibre`: descent of such a formula to quotients `H \ G`.
* `leviIwasawa`: the assembled statement.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LeviIwasawaProof

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj ENNReal Pointwise

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A section of a subgroup functor of the model gives, after base change to the generic fibre
and the generic identification, a rational point of the corresponding subgroup functor. -/
theorem integralPointMap_mem_of_mem (M : IntegralModel ↥𝒪[F] F G)
    {D : SubgroupFunctor M.group} {E : SubgroupFunctor G}
    (hDE : SubgroupFunctor.baseChange (Spec.algebraMap ↥𝒪[F] F) D ≤
      SubgroupFunctor.comap M.genericIso.hom E)
    {x : M.integralSections} (hx : x ∈ D.carrier (Over.mk (𝟙 _))) :
    M.integralPointMap x ∈ IntegralModel.subgroupFunctorPoints E := by
  have h := hDE _ (SubgroupFunctor.baseChangeSectionHom_mem (Spec.algebraMap ↥𝒪[F] F) D hx)
  exact h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem integralPointMap_mem_centralizer (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    {x : M.integralSections} (hx : x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))) :
    M.integralPointMap x ∈
      IntegralModel.subgroupFunctorPoints (Dynamic.centralizer (M.genericCocharacter χ)) :=
  integralPointMap_mem_of_mem M
    ((Dynamic.centralizer_baseChange _ χ).ge.trans (Dynamic.centralizer_le_comap _ _)) hx

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem integralPointMap_mem_unipotent (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    {x : M.integralSections} (hx : x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))) :
    M.integralPointMap x ∈
      IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) :=
  integralPointMap_mem_of_mem M
    ((Dynamic.unipotent_baseChange _ χ).ge.trans (Dynamic.unipotent_le_comap _ _)) hx

/-- **Integrality of the Levi factor.** If `ι l * u` is integral, with `l` a rational point of
the Levi `Z_G(λ)` and `u` a rational point of `U_G(λ)`, then `ι l` and `u` are integral. -/
theorem levi_unipotent_integral [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G)
    (hspecial : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    (l : rationalPoints (M.cellLevi χ)) {u : rationalPoints G}
    (hu : u ∈ IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
    (h : rationalPoints.map (M.cellLeviHom χ) l * u ∈ M.integralPoints) :
    rationalPoints.map (M.cellLeviHom χ) l ∈ M.integralPoints ∧ u ∈ M.integralPoints := by
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField hG hspecial
  set lam := M.genericCocharacter χ
  -- `ι l` lies in the centralizer, hence `ι l * u` in the parabolic
  have hl : rationalPoints.map (M.cellLeviHom χ) l ∈
      IntegralModel.subgroupFunctorPoints (Dynamic.centralizer lam) := by
    rw [← (M.isRepresentedBy_cellLeviHom χ).2]
    exact SubgroupFunctor.mem_range.2 ⟨l, rfl⟩
  have hp : rationalPoints.map (M.cellLeviHom χ) l * u ∈
      (Dynamic.parabolic lam).carrier (Over.mk (𝟙 _)) :=
    mul_mem (Dynamic.centralizer_le_parabolic lam _ hl) (Dynamic.unipotent_le_parabolic lam _ hu)
  rw [← (M.isRepresentedBy_cellParabolicHom χ).2] at hp
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.1 hp
  -- the parabolic point is integral for the dynamic parabolic model
  let φ := IntegralModel.DynamicParabolic.inclusion M χ (M.cellParabolicHom χ)
    (M.cellParabolicHom_closed χ) (M.range_parabolicHom_genericCocharacter χ)
  have hφ : IsClosedSubgroup φ.hom := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hw' : rationalPoints.map (M.cellParabolicHom χ) w ∈ M.integralPoints := by
    rw [rationalPoints.map_apply, hw]; exact h
  obtain ⟨x, hx⟩ := φ.mem_integralPoints_of_map_mem hφ hw'
  set x' : M.integralSections := rationalPoints.map φ.hom x
  have hx' : M.integralPointMap x' = rationalPoints.map (M.cellLeviHom χ) l * u := by
    rw [φ.integralPointMap_naturality, hx, rationalPoints.map_apply, hw]
  have hxP : x' ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := by
    rw [← (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2]
    exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
  obtain ⟨c, hc, d, hd, hcd⟩ := Dynamic.exists_centralizer_mul_unipotent χ hxP
  have hcZ := integralPointMap_mem_centralizer M χ hc
  have hdU := integralPointMap_mem_unipotent M χ hd
  have hsplit : M.integralPointMap c * M.integralPointMap d =
      rationalPoints.map (M.cellLeviHom χ) l * u := by
    rw [← map_mul]
    change M.integralPointMap (c * d) = _
    rw [hcd, hx']
  -- uniqueness of the decomposition
  have hZU : (M.integralPointMap c)⁻¹ * rationalPoints.map (M.cellLeviHom χ) l =
      M.integralPointMap d * u⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hsplit, mul_inv_cancel_right]
  have h1 : (M.integralPointMap c)⁻¹ * rationalPoints.map (M.cellLeviHom χ) l = 1 := by
    refine Dynamic.eq_one_of_mem_centralizer_of_mem_unipotent lam
      (fun _ _ _ _ ha hb => ha.unique _ hb) (mul_mem (inv_mem hcZ) hl) ?_
    rw [hZU]
    exact mul_mem hdU (inv_mem hu)
  have hlc : rationalPoints.map (M.cellLeviHom χ) l = M.integralPointMap c :=
    (inv_mul_eq_one.1 h1).symm
  have hud : u = M.integralPointMap d := by
    rw [h1] at hZU
    exact (mul_inv_eq_one.1 hZU.symm).symm
  exact ⟨hlc ▸ ⟨c, rfl⟩, hud ▸ ⟨d, rfl⟩⟩

section Abstract

variable {Gp Lp : Type*} [Group Gp] [Group Lp] [MeasurableSpace Gp] [MeasurableSpace Lp]
  [MeasurableMul₂ Gp] [MeasurableInv Gp] [MeasurableMul Lp]

/-- **The integration formula `dg = dl du dk`.** Let `j : L → G` be a measurable homomorphism
and `U`, `K` subgroups of `G` with `U` normalized by `j(L)` and `G = j(L) U K`. If the measure
`dl × du` gives mass one to the pairs `(l, u)` with `j(l) u ∈ K`, then for left-invariant
`s`-finite measures `dg`, `dl`, `du` and every measurable `f ≥ 0`,
`∫ f dg = ∫ dl ∫ du dk f (j(l) u k)`, with `dk` the restriction of `dg` to `K`. -/
theorem lintegral_eq_lintegral_levi_unipotent_compact
    (j : Lp →* Gp) (hj : Measurable j) (U K : Subgroup Gp) (hK : MeasurableSet (K : Set Gp))
    (dg : Measure Gp) [SFinite dg] [dg.IsMulLeftInvariant]
    (dl : Measure Lp) [SFinite dl] [dl.IsMulLeftInvariant]
    (du : Measure U) [SFinite du] [du.IsMulLeftInvariant]
    [SFinite (dg.comap (Subtype.val : K → Gp))]
    (hconj : ∀ l, ∀ t ∈ U, j l * t * (j l)⁻¹ ∈ U)
    (hfac : ∀ y : Gp, ∃ l, ∃ t ∈ U, ∃ k ∈ K, y = j l * t * k)
    (hvol : (dl.prod du) {x | j x.1 * (x.2 : Gp) ∈ K} = 1)
    (f : Gp → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂dg = ∫⁻ l, ∫⁻ z : U × K, f (j l * ((z.1 : Gp) * z.2))
      ∂(du.prod (dg.comap Subtype.val)) ∂dl := by
  let jX : Lp × U → Gp := fun x => j x.1 * x.2
  have hjX : Measurable jX :=
    (hj.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  have hfac' : ∀ y, ∃ x₀, ∃ k₀ ∈ K, y = jX x₀ * k₀ := by
    intro y
    obtain ⟨l, t, ht, k, hk, rfl⟩ := hfac y
    exact ⟨(l, ⟨t, ht⟩), k, hk, rfl⟩
  have hσ : ∀ x₀, ∃ σ : Lp × U → Lp × U, MeasurePreserving σ (dl.prod du) (dl.prod du) ∧
      ∀ x, jX (σ x) = (jX x₀)⁻¹ * jX x := by
    rintro ⟨l₀, t₀⟩
    let c : Lp → Gp := fun l => (j l)⁻¹ * (t₀ : Gp)⁻¹ * j l
    have hc : ∀ l, c l ∈ U := fun l => by
      have := hconj l⁻¹ _ (inv_mem t₀.2)
      simpa [c, map_inv] using this
    have hcm : Measurable c :=
      (hj.inv.mul measurable_const).mul hj
    let g : Lp → U → U := fun l t => ⟨c (l₀⁻¹ * l) * t, mul_mem (hc _) t.2⟩
    refine ⟨fun x => (l₀⁻¹ * x.1, g x.1 x.2), ?_, ?_⟩
    · refine (measurePreserving_mul_left dl l₀⁻¹).skew_product (g := g) ?_ ?_
      · exact ((hcm.comp (measurable_fst.const_mul _)).mul
          (measurable_subtype_coe.comp measurable_snd)).subtype_mk
      · filter_upwards with l
        exact map_mul_left_eq_self du ⟨c (l₀⁻¹ * l), hc _⟩
    · rintro ⟨l, t⟩
      simp only [jX, g, c, map_mul, map_inv, mul_inv_rev]
      group
  have key := Langlands.CompactFactorization.lintegral_restrict_lintegral_mul dg K hK
    (dl.prod du) jX hjX hfac' hσ f hf
  rw [show jX ⁻¹' (K : Set Gp) = {x | j x.1 * (x.2 : Gp) ∈ K} from rfl, hvol, one_mul] at key
  rw [← key, ← lintegral_subtype_comap hK]
  change ∫⁻ c : K, ∫⁻ x : Lp × U, f (jX x * c) ∂(dl.prod du) ∂(dg.comap Subtype.val) = _
  have hm : Measurable fun z : (Lp × U) × K => f (jX z.1 * z.2) :=
    hf.comp ((hjX.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun (c : K) (x : Lp × U) => f (jX x * c))
    ((hf.comp ((hjX.comp measurable_snd).mul
      (measurable_subtype_coe.comp measurable_fst))).aemeasurable)]
  rw [lintegral_prod _ (hm.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun l => ?_
  rw [lintegral_prod (fun z : U × K => f (j l * ((z.1 : Gp) * z.2))) ((hf.comp (measurable_const.mul
    ((measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)))).aemeasurable)]
  simp only [jX, mul_assoc]

end Abstract

section AbstractQuotient

variable {Gp Lp : Type*} [Group Gp] [Group Lp]
  [TopologicalSpace Gp] [IsTopologicalGroup Gp] [T2Space Gp] [LocallyCompactSpace Gp]
  [SecondCountableTopology Gp] [MeasurableSpace Gp] [BorelSpace Gp]
  [TopologicalSpace Lp] [IsTopologicalGroup Lp] [T2Space Lp] [LocallyCompactSpace Lp]
  [SecondCountableTopology Lp] [MeasurableSpace Lp] [BorelSpace Lp]

/-- **Descent of a fibred integration formula to quotients.** Suppose that integration over
`G` is integration over `L` of a fibre integral, `∫ f dg = ∫ dl ∫ f (j(l) m(y)) dρ(y)`, for a
continuous homomorphism `j : L → G`. Let `H` be a closed subgroup of `G` and `H_L` a closed
subgroup of `L` with `j(H_L) ≤ H`, with right-invariant measures `dh`, `dh_L` such that `dh` is
the image of `dh_L`, and let `ν`, `ν_L` be quotient measures compatible with them. Then
integration over `H \ G` is integration of `H j(l) m(y)` over `H_L \ L` and `ρ`. -/
theorem lintegral_quotient_eq_of_fibre {Y : Type*} [MeasurableSpace Y]
    (j : Lp →* Gp) (hj : Continuous j)
    (H : Subgroup Gp) (HL : Subgroup Lp) (hf : HL.map j ≤ H)
    (hH : IsClosed (H : Set Gp)) (hHL : IsClosed (HL : Set Lp))
    (dg : Measure Gp) [IsFiniteMeasureOnCompacts dg]
    (dl : Measure Lp) [IsFiniteMeasureOnCompacts dl]
    (dh : Measure H) [dh.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dh]
    [dh.IsOpenPosMeasure]
    (dhL : Measure HL) [dhL.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dhL]
    (hdh : dh = dhL.map (fun h : HL => (⟨j h, hf ⟨h, h.2, rfl⟩⟩ : H)))
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient HL)] [BorelSpace (LeftQuotient HL)]
    (ν : Measure (LeftQuotient H)) (νL : Measure (LeftQuotient HL))
    (hν : IsCompatible H dg dh ν) (hνL : IsCompatible HL dl dhL νL)
    (ρY : Measure Y) [SFinite ρY] (m : Y → Gp) (hm : Measurable m)
    (hA : ∀ f : Gp → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂dg = ∫⁻ l, ∫⁻ y, f (j l * m y) ∂ρY ∂dl)
    (Φ : LeftQuotient H → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂ν = ∫⁻ p, ∫⁻ y, Φ (Quotient.mk _ (j p.out * m y)) ∂ρY ∂νL := by
  have : LocallyCompactSpace HL := hHL.locallyCompactSpace
  have : SecondCountableTopology HL :=
    TopologicalSpace.Subtype.secondCountableTopology (HL : Set Lp)
  obtain ⟨ρ0, -, hρ, -⟩ := exists_continuous_isNormalizingFunction H hH dh
  set ρG : Gp → ℝ≥0∞ := fun g => (ρ0 g : ℝ≥0∞)
  have hρm : Measurable ρG := hρ.measurable
  have hπ : Measurable (leftQuotientMap H) := continuous_quotient_mk'.measurable
  have hjm : Measurable j := hj.measurable
  rw [hν.lintegral_eq_lintegral_mul_comp hH hρ hΦ, hA (fun g => Φ (leftQuotientMap H g) * ρG g) ((hΦ.comp hπ).mul hρm)]
  have hFm : Measurable fun z : Lp × Y =>
      Φ (leftQuotientMap H (j z.1 * m z.2)) * ρG (j z.1 * m z.2) :=
    ((hΦ.comp hπ).mul hρm).comp ((hjm.comp measurable_fst).mul (hm.comp measurable_snd))
  rw [hνL.lintegral_eq_lintegral_quotientAverageENNReal hHL _ hFm.lintegral_prod_right']
  refine lintegral_congr fun p => ?_
  rw [← congrArg (quotientAverageENNReal HL dhL _) (Quotient.out_eq p), quotientAverageENNReal_mk]
  set l := p.out
  have hmk : ∀ (h : HL) (g : Gp), leftQuotientMap H (j h * g) = leftQuotientMap H g := by
    intro h g
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [show g * (j h * g)⁻¹ = (j h)⁻¹ by group]
    exact H.inv_mem (hf ⟨h, h.2, rfl⟩)
  have hnorm : ∀ g : Gp, ∫⁻ h : HL, ρG (j h * g) ∂dhL = 1 := by
    intro g
    have hmap : Measurable fun h : HL => (⟨j h, hf ⟨h, h.2, rfl⟩⟩ : H) :=
      ((hj.comp continuous_subtype_val).subtype_mk _).measurable
    rw [← hρ.lintegral_eq_one g, hdh]
    exact (lintegral_map (hρm.comp (measurable_subtype_coe.mul_const g)) hmap).symm
  calc ∫⁻ h : HL, (∫⁻ y, Φ (leftQuotientMap H (j (h.val * l) * m y)) *
          ρG (j (h.val * l) * m y) ∂ρY) ∂dhL
      = ∫⁻ h : HL, ∫⁻ y, Φ (leftQuotientMap H (j l * m y)) *
          ρG (j h * (j l * m y)) ∂ρY ∂dhL := by
        refine lintegral_congr fun h => lintegral_congr fun y => ?_
        rw [map_mul, mul_assoc, hmk]
    _ = ∫⁻ y, ∫⁻ h : HL, Φ (leftQuotientMap H (j l * m y)) *
          ρG (j h * (j l * m y)) ∂dhL ∂ρY := by
        refine lintegral_lintegral_swap ?_
        exact (((hΦ.comp hπ).comp (measurable_const.mul (hm.comp measurable_snd))).mul
          (hρm.comp ((hjm.comp (measurable_subtype_coe.comp measurable_fst)).mul
            (measurable_const.mul (hm.comp measurable_snd))))).aemeasurable
    _ = ∫⁻ y, Φ (leftQuotientMap H (j l * m y)) ∂ρY := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (f := fun h : HL => ρG (j h * (j l * m y)))
          (hρm.comp ((hjm.comp measurable_subtype_coe).mul_const _)), hnorm, mul_one]

end AbstractQuotient

attribute [local instance] leviPointTop leviPointGroup leviPointMeasurable leviPointBorel

section Concrete

variable [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Levi maps into the centralizer `Z_G(λ)`. -/
theorem cellLeviHom_mem_centralizer (l : rationalPoints (M.cellLevi χ)) :
    rationalPoints.map (M.cellLeviHom χ) l ∈
      IntegralModel.subgroupFunctorPoints (Dynamic.centralizer (M.genericCocharacter χ)) :=
  (M.isRepresentedBy_cellLeviHom χ).2 ▸ SubgroupFunctor.mem_range.2 ⟨l, rfl⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Levi normalizes `U_G(λ)`. -/
theorem cellLeviHom_conj_mem_unipotent (l : rationalPoints (M.cellLevi χ))
    (t : rationalPoints G)
    (ht : t ∈ IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))) :
    rationalPoints.map (M.cellLeviHom χ) l * t * (rationalPoints.map (M.cellLeviHom χ) l)⁻¹ ∈
      IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) :=
  Dynamic.conj_mem_unipotent _
    (Dynamic.centralizer_le_parabolic _ _ (cellLeviHom_mem_centralizer M χ l)) ht

/-- **The Iwasawa decomposition** `G(F) = L(F) U(F) K`. -/
theorem levi_unipotent_integral_factor (hG : IsConnectedReductive G)
    (hspecial : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (y : rationalPoints G) :
    ∃ l, ∃ t ∈ IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)),
      ∃ k ∈ M.integralPoints, y = rationalPoints.map (M.cellLeviHom χ) l * t * k := by
  have : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  have hy : y ∈ Set.range (rationalPoints.map (M.cellParabolicHom χ)) *
      (M.integralPoints : Set (rationalPoints G)) := by
    rw [M.cellIwasawa χ hG hspecial]; trivial
  obtain ⟨_, ⟨w, rfl⟩, k, hk, rfl⟩ := hy
  have hw : rationalPoints.map (M.cellParabolicHom χ) w ∈
      (Dynamic.parabolic (M.genericCocharacter χ)).carrier (Over.mk (𝟙 _)) := by
    rw [← (M.isRepresentedBy_cellParabolicHom χ).2]
    exact SubgroupFunctor.mem_range.2 ⟨w, rfl⟩
  obtain ⟨z, hz, t, ht, hzt⟩ := Dynamic.exists_centralizer_mul_unipotent _ hw
  rw [← (M.isRepresentedBy_cellLeviHom χ).2] at hz
  obtain ⟨l, rfl⟩ := SubgroupFunctor.mem_range.1 hz
  exact ⟨l, t, ht, k, hk, by rw [← hzt]; rfl⟩

end Concrete

/-- The quotient Iwasawa formula `dg = dl du dk` through the Levi of an integral cocharacter. -/
theorem leviIwasawa : LeviIwasawaStatement.{u} := by
  intro F _ _ _ _ G _ _ hG M hspecial χ _ _ dg _ dl _ du _ hdgK hdlK hduK H HL hf hH hHH
    dh _ _ dhL _ _ hdh _ _ _ _ ν νL hν hνL Φ hΦ
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  have : T2Space (rationalPoints (M.cellLevi χ)) := rationalPoint_t2Space F (M.cellLevi χ)
  have : LocallyCompactSpace (rationalPoints (M.cellLevi χ)) :=
    rationalPoint_locallyCompactSpace F (M.cellLevi χ)
  have : SecondCountableTopology (rationalPoints (M.cellLevi χ)) :=
    rationalPoint_secondCountableTopology F (M.cellLevi χ)
  have hj : Continuous (rationalPoints.map (M.cellLeviHom χ)) :=
    continuous_rationalPointMap F (M.cellLeviHom χ).hom.hom
  -- topology and measure-theoretic facts
  have hUc : IsClosed (IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ)) : Set (rationalPoints G)) :=
    isClosed_rationalPoint_subgroup F _ (Dynamic.Affine.unipotentHom _)
      (Dynamic.Affine.isRepresentedBy_unipotentHom _)
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
  have : LocallyCompactSpace (IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ))) := hUc.locallyCompactSpace
  have : SecondCountableTopology (IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hKm : MeasurableSet (M.integralPoints : Set (rationalPoints G)) :=
    (M.isOpen_integralPoints_localField).measurableSet
  have : IsFiniteMeasure (dg.comap (Subtype.val : M.integralPoints → rationalPoints G)) := by
    constructor
    have h := (MeasurableEmbedding.subtype_coe hKm).comap_apply dg Set.univ
    rw [Set.image_univ, Subtype.range_coe] at h
    have h' : (dg.comap (Subtype.val : M.integralPoints → rationalPoints G)) Set.univ = 1 :=
      h.trans hdgK
    rw [h']
    exact ENNReal.one_lt_top
  -- the volume of `{(l, u) | l u ∈ K}`
  have hvol : (dl.prod du) {x | rationalPoints.map (M.cellLeviHom χ) x.1 *
      (x.2 : rationalPoints G) ∈ M.integralPoints} = 1 := by
    have hset : {x : rationalPoints (M.cellLevi χ) × IntegralModel.subgroupFunctorPoints
          (Dynamic.unipotent (M.genericCocharacter χ)) |
          rationalPoints.map (M.cellLeviHom χ) x.1 * (x.2 : rationalPoints G) ∈
            M.integralPoints} =
        (rationalPoints.map (M.cellLeviHom χ) ⁻¹' (M.integralPoints : Set (rationalPoints G))) ×ˢ
          {t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) |
            (t : rationalPoints G) ∈ M.integralPoints} := by
      ext ⟨l, t⟩
      constructor
      · intro h
        exact levi_unipotent_integral hG M hspecial χ l t.2 h
      · rintro ⟨hl, ht⟩
        exact M.integralPoints.mul_mem hl ht
    rw [hset, Measure.prod_prod, hdlK, hduK, mul_one]
  -- `H_L` is closed, being the preimage of `H`
  have hinj : Function.Injective (rationalPoints.map (M.cellLeviHom χ)) := by
    have : IsClosedImmersion (M.cellLeviHom χ).hom.hom.left := M.cellLeviHom_closed χ
    exact (isClosedEmbedding_rationalPointMap F (M.cellLeviHom χ).hom.hom).injective
  have hHLc : IsClosed (HL : Set (rationalPoints (M.cellLevi χ))) := by
    have hpre : (HL : Set (rationalPoints (M.cellLevi χ))) =
        rationalPoints.map (M.cellLeviHom χ) ⁻¹' (H : Set (rationalPoints G)) := by
      ext x
      constructor
      · intro hx
        exact hf ⟨x, hx, rfl⟩
      · intro hx
        obtain ⟨y, hy, hyx⟩ := hHH hx
        exact hinj hyx ▸ hy
    rw [hpre]
    exact hH.preimage hj
  have hm : Measurable fun z : IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ)) × M.integralPoints =>
      (z.1 : rationalPoints G) * z.2 :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  refine (lintegral_quotient_eq_of_fibre _ hj H HL hf hH hHLc dg dl dh dhL hdh ν νL hν hνL
    (du.prod (dg.comap Subtype.val)) _ hm
    (fun f hf => lintegral_eq_lintegral_levi_unipotent_compact _ hj.measurable _ _ hKm dg dl du
      (cellLeviHom_conj_mem_unipotent M χ) (levi_unipotent_integral_factor M χ hG hspecial)
      hvol f hf) Φ hΦ).trans ?_
  refine lintegral_congr fun p => ?_
  have hπ : Measurable (leftQuotientMap H) := continuous_quotient_mk'.measurable
  exact lintegral_prod (fun z : IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ)) × M.integralPoints =>
      Φ (Quotient.mk _ (rationalPoints.map (M.cellLeviHom χ) p.out *
        ((z.1 : rationalPoints G) * z.2))))
    (hΦ.comp (hπ.comp (measurable_const.mul hm))).aemeasurable

end Langlands.Endoscopy.Weighted.LeviIwasawaProof
