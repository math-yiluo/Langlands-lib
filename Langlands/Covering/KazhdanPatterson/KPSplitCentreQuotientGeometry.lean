import Langlands.Covering.CentralCoverPowerSplitting
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaStatement
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.SplitCoverLeftCosetProjection
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The Kazhdan–Patterson quotient by positive scalars -/

noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

private def positiveUnitRoot (m : ℕ) : ℝ≥0ˣ →* ℝ≥0ˣ :=
  Units.map (NNReal.rpowMonoidHom ((m : ℝ)⁻¹))

private theorem continuous_positiveUnitRoot (m : ℕ) : Continuous (positiveUnitRoot m) :=
  Continuous.units_map _ (NNReal.continuous_rpow_const (by positivity))

private def positiveUnitPower (m : ℕ) (hm : m ≠ 0) : ℝ≥0ˣ ≃ₜ ℝ≥0ˣ where
  toFun x := x ^ m
  invFun := positiveUnitRoot m
  left_inv x := Units.ext (NNReal.pow_rpow_inv_natCast x.val hm)
  right_inv x := Units.ext (NNReal.rpow_inv_natCast_pow x.val hm)
  continuous_toFun := continuous_id.pow m
  continuous_invFun := continuous_positiveUnitRoot m

private theorem powerMapOpenAtOne_positiveUnits (m : ℕ) (hm : m ≠ 0) :
    PowerMapOpenAtOne ℝ≥0ˣ m := by
  have h := (positiveUnitPower m hm).map_nhds_eq 1
  change Filter.map (fun x : ℝ≥0ˣ => x ^ m) (𝓝 1) = 𝓝 ((1 : ℝ≥0ˣ) ^ m) at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

local notation "dNorm" => AdelicBlockDeterminantCharacter.determinantNorm K r

private def scalarSection : ℝ≥0ˣ →ₜ* AdelicGL K r :=
  (AdelicGL.scalar K r).comp ((PositiveRealIdeles.full K).comp
    ⟨positiveUnitRoot (Module.finrank ℚ K * r), continuous_positiveUnitRoot _⟩)

private theorem determinantNorm_scalarSection (hr : r ≠ 0) (t : ℝ≥0ˣ) :
    dNorm (scalarSection (K := K) (r := r) t) = t := by
  change dNorm (AdelicGL.scalar K r (PositiveRealIdeles.full K
    (positiveUnitRoot (Module.finrank ℚ K * r) t))) = t
  rw [AdelicBlockDeterminantCharacter.determinantNorm_scalar,
    PositiveRealIdeles.absoluteValue_full, ← pow_mul]
  exact (positiveUnitPower _ (mul_ne_zero Module.finrank_pos.ne' hr)).right_inv t

private theorem mem_splitCentre_iff_scalarSection (hr : r ≠ 0) (g : AdelicGL K r) :
    g ∈ AdelicGL.splitCentre K r ↔ scalarSection (dNorm g) = g := by
  constructor
  · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
    let m := Module.finrank ℚ K * r
    let e := positiveUnitPower m (mul_ne_zero Module.finrank_pos.ne' hr)
    have ht : scalarSection (K := K) (r := r) (e t) =
        AdelicGL.scalar K r (PositiveRealIdeles.full K t) :=
      congrArg (fun x => AdelicGL.scalar K r (PositiveRealIdeles.full K x)) (e.left_inv t)
    change scalarSection (dNorm (AdelicGL.scalar K r (PositiveRealIdeles.full K t))) =
      AdelicGL.scalar K r (PositiveRealIdeles.full K t)
    rw [← ht, determinantNorm_scalarSection hr]
  · intro hg
    refine ⟨PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * r) (dNorm g)),
      ⟨_, rfl⟩, hg⟩

private theorem scalarSection_commute (t : ℝ≥0ˣ) (g : AdelicGL K r) :
    Commute (scalarSection t) g :=
  AdelicGL.scalar_commute K r _ g

private def normalize (hr : r ≠ 0) : AdelicGL K r →* AdelicGL.determinantNormOne K r where
  toFun g := ⟨(scalarSection (dNorm g))⁻¹ * g, by
    change dNorm ((scalarSection (dNorm g))⁻¹ * g) = 1
    rw [map_mul, map_inv, determinantNorm_scalarSection hr, inv_mul_cancel]⟩
  map_one' := by
    apply Subtype.ext
    change (scalarSection (dNorm 1))⁻¹ * 1 = (1 : AdelicGL K r)
    simp
  map_mul' := by
    intro g h
    apply Subtype.ext
    change (scalarSection (dNorm (g * h)))⁻¹ * (g * h) =
      ((scalarSection (dNorm g))⁻¹ * g) * ((scalarSection (dNorm h))⁻¹ * h)
    rw [map_mul, map_mul, mul_inv_rev]
    calc
      _ = (scalarSection (dNorm g))⁻¹ *
          ((scalarSection (dNorm h))⁻¹ * g) * h := by
        rw [(scalarSection_commute (dNorm h) (scalarSection (dNorm g))).inv_inv.eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [(scalarSection_commute (dNorm h) g).inv_left.eq]
        simp only [mul_assoc]

private theorem continuous_normalize (hr : r ≠ 0) : Continuous (normalize (K := K) hr) :=
  continuous_induced_rng.2
    ((scalarSection.continuous.comp (dNorm).continuous).inv.mul continuous_id)

private theorem normalize_eq_one_iff (hr : r ≠ 0) (g : AdelicGL K r) :
    normalize hr g = 1 ↔ g ∈ AdelicGL.splitCentre K r := by
  rw [mem_splitCentre_iff_scalarSection hr]
  rw [Subtype.ext_iff]
  change (scalarSection (dNorm g))⁻¹ * g = 1 ↔ scalarSection (dNorm g) = g
  rw [inv_mul_eq_one]

private def normOneCoordinates (hr : r ≠ 0) :
    AdelicGL K r ≃ₜ (ℝ≥0ˣ × AdelicGL.determinantNormOne K r) where
  toFun g := (dNorm g, normalize hr g)
  invFun x := scalarSection x.1 * x.2.val
  left_inv g := by
    change scalarSection (dNorm g) * ((scalarSection (dNorm g))⁻¹ * g) = g
    simp
  right_inv x := by
    have hx : dNorm x.2.val = 1 := x.2.property
    have hd : dNorm (scalarSection x.1 * x.2.val) = x.1 := by
      rw [map_mul, determinantNorm_scalarSection hr, hx, mul_one]
    refine Prod.ext hd (Subtype.ext ?_)
    change (scalarSection (dNorm (scalarSection x.1 * x.2.val)))⁻¹ *
      (scalarSection x.1 * x.2.val) = x.2.val
    rw [hd, inv_mul_cancel_left]
  continuous_toFun := (dNorm).continuous.prodMk (continuous_normalize hr)
  continuous_invFun := (scalarSection.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "Z" => kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' Z

/-- The projection to determinant norm one after dividing by the lifted positive scalars. -/
def kpSplitCentreQuotientProjection (hr : r ≠ 0) :
    (D.cocycle.Extension ⧸ Z) →* AdelicGL.determinantNormOne K r :=
  QuotientGroup.lift Z ((normalize hr).comp p) <| by
    rw [kpSplitCentreLift, Subgroup.closure_le]
    rintro y ⟨x, hx, rfl⟩
    change normalize hr (p (x ^ n)) = 1
    rw [map_pow, map_pow, (normalize_eq_one_iff hr _).mpr hx, one_pow]

/-- The norm-one projection leaves a norm-one linear image unchanged. -/
theorem kpSplitCentreQuotientProjection_val_of_normOne (hr : r ≠ 0) (x : D.cocycle.Extension)
    (hx : p x ∈ AdelicGL.determinantNormOne K r) :
    (kpSplitCentreQuotientProjection D hr (q x)).val = p x := by
  change dNorm (p x) = 1 at hx
  change (scalarSection (dNorm (p x)))⁻¹ * p x = p x
  rw [hx, map_one, inv_one, one_mul]

/-- Dividing out the positive scalars preserves every finite-place matrix. -/
theorem kpSplitCentreQuotientProjection_eval_finite (hr : r ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (x : D.cocycle.Extension) :
    kpAdelicGLEval r (.inl v) (kpSplitCentreQuotientProjection D hr (q x)).val =
      x.right (.inl v) := by
  have he (t : ℝ≥0ˣ) : kpAdelicGLEval r (.inl v) (scalarSection t) = 1 := by
    let a := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * r) t)
    change Matrix.GeneralLinearGroup.map (kpAdeleEval (.inl v))
      (Matrix.GeneralLinearGroup.scalar (Fin r) a) = 1
    rw [Matrix.GeneralLinearGroup.map_scalar]
    have ha : Units.map (kpAdeleEval (.inl v)).toMonoidHom a = 1 := by
      apply Units.ext
      change (finitePlaceCompletionRingEquiv v).symm (a.val.2 v) = 1
      rw [show a.val.2 v = 1 from rfl, map_one]
    exact (congrArg (Matrix.GeneralLinearGroup.scalar (Fin r)) ha).trans (map_one _)
  change kpAdelicGLEval r (.inl v) ((scalarSection (dNorm (p x)))⁻¹ * p x) = _
  rw [map_mul, map_inv, he, inv_one, one_mul, kpNumberFieldAdelicProjection_apply,
    kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The projected map on the quotient is continuous, open and surjective. -/
theorem kpSplitCentreQuotientProjection_isOpenQuotientMap (hr : r ≠ 0) :
    letI := D.adelicTopology
    IsOpenQuotientMap (kpSplitCentreQuotientProjection D hr) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let e := normOneCoordinates (K := K) hr
  have hc : Continuous (fun x : D.cocycle.Extension => normalize hr (p x)) :=
    (continuous_normalize hr).comp (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have ho : IsOpenMap (fun x : D.cocycle.Extension => normalize hr (p x)) :=
    (isOpenMap_snd.comp e.isOpenMap).comp (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
  have hs : Surjective (fun x : D.cocycle.Extension => normalize hr (p x)) :=
    (Prod.snd_surjective.comp e.surjective).comp (kpNumberFieldAdelicProjection_surjective D)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hs' : Surjective (kpSplitCentreQuotientProjection D hr ∘ q) := hs
  refine ⟨hs'.of_comp, hq.continuous_comp_iff.mp hc, ?_⟩
  intro U hU
  have hU' := ho _ (hq.continuous.isOpen_preimage U hU)
  rwa [show (fun x : D.cocycle.Extension => normalize hr (p x)) =
    kpSplitCentreQuotientProjection D hr ∘ q from rfl, image_comp,
    hq.surjective.image_preimage] at hU'

variable [Finite A]

include hOpen hπ in
/-- The lifted positive scalar subgroup is the range of a continuous lift of the section of
the determinant norm. The coefficient group is killed by the covering degree `n`. -/
theorem exists_kpSplitCentreLift_eq_range (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) :
    letI := D.adelicTopology
    ∃ s : ℝ≥0ˣ →* D.cocycle.Extension, Continuous s ∧
      (∀ t, p (s t) = scalarSection t) ∧ Z = s.range := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let e := GeneralLinearGroupPoints.adelicHomeomorph K r
  let j := e.symm.toMonoidHom.comp (scalarSection (K := K) (r := r)).toMonoidHom
  obtain ⟨s, ⟨hsc, hsj⟩, _⟩ :=
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).existsUnique_lift_of_powers j
      (e.symm.continuous.comp scalarSection.continuous)
      (fun m hm => (positiveUnitPower m hm.ne').bijective)
      (fun m hm => powerMapOpenAtOne_positiveUnits m hm.ne')
  have hs (t : ℝ≥0ˣ) : p (s t) = scalarSection t :=
    e.symm.injective (hsj t)
  refine ⟨s, hsc, hs, le_antisymm ?_ ?_⟩
  · rw [kpSplitCentreLift, Subgroup.closure_le]
    rintro y ⟨x, hx, rfl⟩
    refine ⟨(dNorm (p x)) ^ n, ?_⟩
    rw [map_pow]
    apply pow_eq_of_map_eq_of_central_kernel n p (kpNumberFieldAdelicProjection_ker_le_center D)
      (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz))
    exact (hs _).trans ((mem_splitCentre_iff_scalarSection hr _).mp hx)
  · rintro y ⟨t, rfl⟩
    obtain ⟨u, hu : u ^ n = t⟩ := (positiveUnitPower n (NeZero.ne n)).surjective t
    refine Subgroup.subset_closure ⟨s u, (mem_splitCentre_iff_scalarSection hr _).mpr ?_, ?_⟩
    · rw [hs, determinantNorm_scalarSection hr]
    · rw [← map_pow, hu]

include hOpen hπ in
/-- The lifted positive scalars are closed in the adelic covering group. -/
theorem isClosed_kpSplitCentreLift (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) :
    @IsClosed _ D.adelicTopology (Z : Set D.cocycle.Extension) := by
  let := D.adelicTopology
  let : T2Space D.cocycle.Extension :=
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  obtain ⟨s, hsc, hs, hsZ⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  have hSet : (Z : Set D.cocycle.Extension) = {x | s (dNorm (p x)) = x} := by
    rw [hsZ]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change s (dNorm (p (s t))) = s t
      rw [hs, determinantNorm_scalarSection hr]
    · exact fun h => ⟨_, h⟩
  rw [hSet]
  exact isClosed_eq ((hsc.comp (dNorm).continuous).comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)) continuous_id

include hOpen hπ in
/-- The quotient by the lifted positive scalars is Hausdorff. -/
theorem kpSplitCentreQuotient_t2Space (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) :
    letI := D.adelicTopology
    T2Space (D.cocycle.Extension ⧸ Z) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := isClosed_kpSplitCentreLift D hOpen hπ hr hA
  infer_instance

include hOpen hπ in
/-- The norm-one projection is proper. Its kernel is the image of the finite coefficient
group, since each element over the scalar section has a representative in that group. -/
theorem isProperMap_kpSplitCentreQuotientProjection (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) :
    letI := D.adelicTopology
    IsProperMap (kpSplitCentreQuotientProjection D hr) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr
  obtain ⟨s, _, hs, hsZ⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  apply isProperMap_groupHom_of_finiteKernel hq.continuous hq.isOpenMap hq.surjective
  refine (finite_range (q ∘ inl D.cocycle)).subset ?_
  rintro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  have hx : p x ∈ AdelicGL.splitCentre K r :=
    (normalize_eq_one_iff hr _).mp (MonoidHom.mem_ker.mp hz)
  let y := (s (dNorm (p x)))⁻¹ * x
  have hy : p y = 1 := by
    change p ((s (dNorm (p x)))⁻¹ * x) = 1
    rw [map_mul, map_inv, hs, (mem_splitCentre_iff_scalarSection hr _).mp hx, inv_mul_cancel]
  refine ⟨y.left, ?_⟩
  change q (inl D.cocycle y.left) = q x
  rw [← (kpNumberFieldAdelicProjection_eq_one_iff D y).mp hy]
  have hs' : q (s (dNorm (p x))) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [hsZ]
    exact ⟨_, rfl⟩
  change q ((s (dNorm (p x)))⁻¹ * x) = q x
  rw [map_mul, map_inv, hs', inv_one, one_mul]

end Langlands.KazhdanPatterson
