import Langlands.Covering.KazhdanPatterson.KPCoverPowerTransfer
import Langlands.Covering.KazhdanPatterson.KPCommonQuotient
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability

/-! # The Weyl-normalized transfer of covering tests to the general linear group -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula GeneralLinear

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "R" => Matrix (Fin r) (Fin r) F
local notation "G" => GeneralLinear r F

/-- The factor relating Lie and group discriminant square roots on `GL`. -/
def kpDetDelta (x : G) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F x.val.det ^ (r - 1))

theorem kpLieDelta_matrix {x : G} (hx : IsRegularSemisimple x) :
    kpLieDelta F x.val = kpWeylDiscriminantFactor x * kpDetDelta x := by
  unfold kpLieDelta kpWeylDiscriminantFactor kpDetDelta
  rw [BaseChange.adjointEta_generalLinear_eq x hx, absE_toReal_eq_residueNormalizedAbsoluteValue,
    map_mul, map_pow, Real.sqrt_mul (AbsoluteValue.nonneg _ _)]

private theorem det_ne (x : G) : (kpDetDelta x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (pow_pos (AbsoluteValue.pos _ x.det_ne_zero) _)).ne'

private theorem det_conj (x u : G) : kpDetDelta (u⁻¹ * x * u) = kpDetDelta x := by
  have he : determinant (u⁻¹ * x * u) = determinant x := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  unfold kpDetDelta
  rw [show (u⁻¹ * x * u).val.det = x.val.det from congrArg Units.val he]

private theorem det_local (x : G) : ∀ᶠ y in 𝓝 x, kpDetDelta y = kpDetDelta x := by
  let a := LocalField.residueNormalizedAbsoluteValue F
  have ha : IsNonarchimedean a := LocalField.residueNormalizedAbsoluteValue_add_le_max F
  have hd : Continuous (fun y : G => y.val.det) := Units.continuous_val.matrix_det
  have hc : Continuous (fun y : G => a (y.val.det - x.val.det)) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp (hd.sub continuous_const)
  have hp : a (x.val.det - x.val.det) < a x.val.det := by simpa using a.pos x.det_ne_zero
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  have he : a y.val.det = a x.val.det := by
    simpa only [sub_add_cancel] using ha.add_eq_right_of_lt a.map_neg
      (show a (y.val.det - x.val.det) < a x.val.det from hy)
  exact congrArg (fun t => Real.sqrt (t ^ (r - 1))) he

/-- Restrict to the unit group and correct for the change of discriminant
normalization at the root and its power. -/
def kpMatrixRootTest (n : ℕ) (f : R → ℂ) (x : G) : ℂ :=
  ((kpDetDelta x : ℂ) / kpDetDelta (x ^ n)) * f x.val

private theorem test_mem (n : ℕ) (f : SchwartzBruhat R)
    (hf : Function.support (f : R → ℂ) ⊆ {x | IsUnit x}) :
    kpMatrixRootTest n f ∈ schwartzBruhatSubmodule G := by
  let : T2Space F := LocalFieldTopology.t2Space F
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have : T2Space R := t2Space_of_finiteDimensional F _
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  have hk : IsCompact (Units.val ⁻¹' Function.support (f : R → ℂ)) := by
    rw [hVal.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨(hf hx : IsUnit x).unit, rfl⟩), ← SchwartzBruhat.tsupport_eq_support]
    exact f.hasCompactSupport
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr ?_, HasCompactSupport.intro hk ?_⟩
  · intro x
    have hp : Continuous (fun y : G => y ^ n) := continuous_id.pow n
    filter_upwards [det_local x, hp.continuousAt.eventually (det_local (x ^ n)),
      Units.continuous_val.continuousAt.eventually (f.locallyConstant.eventually_eq x.val)]
      with y h1 h2 h3
    simp only [kpMatrixRootTest, h1, h2, h3]
  · intro x hx
    exact mul_eq_zero_of_right _ (not_not.mp hx)

private theorem root_orbit (x : G) (ν : Measure (LeftQuotient (BaseChange.glCentralizer x)))
    (f : R → ℂ) (n : ℕ) :
    orbitalIntegral x ν (kpMatrixRootTest n f) =
      ((kpDetDelta x : ℂ) / kpDetDelta (x ^ n)) * kpOrbitOnQuotient _ ν x.val f := by
  unfold orbitalIntegral twistedOrbitalIntegral kpOrbitOnQuotient
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have he (u : G) : (u⁻¹ * x * u) ^ n = u⁻¹ * x ^ n * u := by
    simpa only [inv_inv] using (conj_pow (a := u⁻¹) (b := x) (i := n))
  conv_lhs => rw [← Quotient.out_eq q, twistedOrbitFunction_mk, MonoidHom.id_apply,
    kpMatrixRootTest, det_conj, he, det_conj]
  rfl

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem matrix_regular {x : G} (hx : IsRegularSemisimple x) :
    x.val ∈ regularSet F R := by
  change adjointEta F x.val ≠ 0
  rw [BaseChange.adjointEta_generalLinear_eq x hx]
  have hd := BaseChange.det_ordinaryWeylDifferential x hx
  exact mul_ne_zero (show BaseChange.weylDiscriminant x ≠ 0 from hd.2 ▸ hd.1.ne_zero)
    (pow_ne_zero _ x.det_ne_zero)

variable [CharZero F]

set_option maxHeartbeats 800000 in
/-- The matrix-algebra match gives the Weyl-normalized Hecke identity. -/
theorem kpMatrixHecke [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {τ : CentralTwoCocycle G (rootsOfUnity n F)} {D : LocalSplitData (projection τ)} {p : G → τ.Extension}
    [μ.IsHaarMeasure] {φ : @SchwartzBruhat τ.Extension D.topology}
    {f : SchwartzBruhat R} {x : G}
    (h : KPCoverPowerMatch (τ := τ) F (D := D) n p μ φ x.val f) (hy : IsRegularSemisimple (x ^ n)) :
    KPHeckeIntegralIdentity (n := n) τ (kpMatrixRootTest n f) φ.val x (p x) := by
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have hx := kpRegular_of_regular_pow hy
  have hy' : x.val ^ n ∈ regularSet F R := by
    rw [← Units.val_pow_eq_pow_val]
    exact matrix_regular hy
  obtain ⟨g, hg, hm⟩ := h x rfl (matrix_regular hx) hy'
  have he : conjugationCentralizer x.val = BaseChange.glCentralizer x := by
    ext u
    rw [BaseChange.glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff,
      mem_conjugationCentralizer_iff]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  intro ν hν hi
  have ht := hm.commonQuotient (matrix_regular hx) hy' _ he ν hi
  have ho : kpOrbitOnQuotient _ ν (x.val ^ n) g = coverOrbitalIntegral τ x (p x) ν φ.val := by
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have heq := hg (sectionMap τ (Quotient.out q))⁻¹
    rw [map_inv, projection_sectionMap, inv_inv, conjugationHomeomorph_apply, inv_inv] at heq
    exact heq
  rw [ho, ← Units.val_pow_eq_pow_val, kpLieDelta_matrix hx, kpLieDelta_matrix hy,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul] at ht
  rw [root_orbit]
  apply mul_left_cancel₀ (det_ne (x ^ n))
  rw [← mul_assoc, mul_comm (kpDetDelta (x ^ n) : ℂ), ← ht]
  field_simp [det_ne (x ^ n)]

variable {c : ℤ} {ζ : F}

set_option maxHeartbeats 800000 in
/-- Every covering test admits one test on the linear group with the Hecke
integral identity at every element with regular semisimple power. -/
theorem kpMatrixPowerTransfer (h : KPMezoAssumptionOne n r c) (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))) :
    letI := D.topology
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ φ : SchwartzBruhat σ.Extension, ∃ f : SchwartzBruhat G,
      ∀ x : G, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H c x) := by
  let := D.topology
  intro σ
  let p := kpTwistedStarMap hn κ H c
  intro φ
  have hp : Continuous p := by
    by_cases hr' : 2 ≤ r
    · exact continuous_kpTwistedStarMap_of_odd hn κ H c D (h 2 (by decide) hr').1.odd_of_right
    apply continuous_iff_continuousAt.mpr
    intro x
    apply kpRegularStarContinuity hn κ H c D x
    apply Irreducible.separable
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, show r = 1 by omega, Nat.cast_one]
  have hc (u : σ.Extension) (z : G) : p (projection σ u * z * (projection σ u)⁻¹) =
      u * p z * u⁻¹ := by
    have he := kpTwistedStarMap_conj hn κ H c (projection σ u⁻¹) z
    change p ((projection σ u⁻¹)⁻¹ * z * projection σ u⁻¹) =
      (sectionMap σ (projection σ u⁻¹))⁻¹ * p z * sectionMap σ (projection σ u⁻¹) at he
    rw [sectionMap_inv_mul_mul_eq_of_projection, map_inv, inv_inv, inv_inv] at he
    exact he
  let : NeZero r := ⟨hr.ne'⟩
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : LocallyCompactSpace G :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)).locallyCompactSpace
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨b, hb, hm⟩ := kpCoverPowerTransfer (D := D) Matrix.toLinAlgEquiv' h (by simp) hζ hn
    (Measure.haar : Measure G) hA p hp (projection_kpTwistedStarMap hn κ H c) hc φ
  exact ⟨⟨_, test_mem n b hb⟩, fun x hx => kpMatrixHecke (D := D) (hm x.val) hx⟩

end Langlands.KazhdanPatterson
