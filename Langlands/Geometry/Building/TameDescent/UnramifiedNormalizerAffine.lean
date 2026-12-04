import Langlands.Geometry.Building.TameDescent.ChartCocharacterAction
import Langlands.Geometry.Building.IntegerValuationBoundedBuildingOrbits
import Langlands.Geometry.Building.IntegerValuationBoundedGeometry
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.Geometry.Building.GenericVertexApartmentRigidity
import Langlands.Geometry.Building.UnramifiedRetractionDistanceProof
import Langlands.Geometry.Building.UnramifiedCentralizerNormOneBoundednessProof
import Langlands.Geometry.Building.UnramifiedZeroRootFiltrationBoundedProof
import Langlands.Geometry.Building.CentralizerDatumOfStructure
import Langlands.Geometry.Building.OmegaCompatibleApartmentComparison
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Normalizer equivariance of an affine slice over the maximal unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

variable {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private local instance (A : BuildingData F G) : MulAction (normalizerPoints A.i) A.Apartment :=
  inferInstanceAs (MulAction (normalizerPoints A.i) A.apartment.Apartment)

/-- The displacement cocycle `n ↦ n • x -ᵥ x` of the normalizer action on any KP
apartment class, over an arbitrary field. -/
private theorem apartment_displacement_mul {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom] {ω : kˣ → ℝ}
    (D : KPApartmentData i ω) (x : D.Apartment) (n m : normalizerPoints i) :
    (n * m) • x -ᵥ x = translationAction i n (m • x -ᵥ x) + (n • x -ᵥ x) := by
  rw [mul_smul]
  have h := ((D.normalizerAffineEquiv n).toAffineMap.linear_apply_vsub (m • x) x).symm
  change n • (m • x) -ᵥ n • x = translationAction i n (m • x -ᵥ x) at h
  rw [← h, vsub_add_vsub_cancel]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
private theorem centralizer_lattice_power (B : BuildingData F G) (z : rationalPoints B.centralizer.Z) :
    ∃ (r : ℕ) (b : cocharacterLattice B.S) (k : rationalPoints B.centralizer.Z),
      r ≠ 0 ∧ k ∈ characterValuationKernel (valuation F) B.centralizer.Z ∧
      z ^ r = B.cocharacterCentralizerPoint b (baseUniformizerUnit F) * k := by
  let Z := B.centralizer.Z
  let s := B.centralizer.s
  have hsplit : IsSplitComponent s := by
    apply IsMaximalSplitTorus.isSplitComponent
    · apply IsMaximalSplitTorus.of_comp B.centralizer.isClosedSubgroup
      rw [B.centralizer.comp_eq]
      exact B.isMaximalSplitTorus
    · apply isCentral_of_range_le_torusCentralizer B.centralizer.isRepresentedBy.1
      rw [B.centralizer.comp_eq]
      exact B.centralizer.isRepresentedBy.2.le
  have hZ : IsConnectedReductive Z :=
    B.isMaximalSplitTorus.1.1.isConnectedReductive_centralizer_of_dynamic
      dynamicCentralizerReductive B.isConnectedReductive B.i B.centralizer.j
      B.centralizer.isRepresentedBy B.centralizer.isClosedSubgroup
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hZ hsplit
  have hindex := hsplit.finiteIndex_range_characterRestrict hZ
  let := CocharacterUniformizer.latticePairing_isPerfPair K B.S B.isMaximalSplitTorus.1.1
  let N := (characterRestrict s).range.index
  let e := AddMonoidHom.ofInjective hinj
  let m : characterLattice B.S →+ (characterRestrict s).range :=
    { toFun := fun α => ⟨N • (rationalCharacters.equivCharacterLattice B.S).symm α,
        AddSubgroup.nsmul_index_mem _ _⟩
      map_zero' := Subtype.ext (by
        change N • (rationalCharacters.equivCharacterLattice B.S).symm 0 = 0
        rw [AddEquiv.map_zero, smul_zero])
      map_add' := by
        intro α β
        apply Subtype.ext
        change N • (rationalCharacters.equivCharacterLattice B.S).symm (α + β) =
          N • (rationalCharacters.equivCharacterLattice B.S).symm α +
            N • (rationalCharacters.equivCharacterLattice B.S).symm β
        rw [AddEquiv.map_add, smul_add] }
  let ν := IntegerValuation.rationalCharacterValuation (valuation F) Z
  let ψ : characterLattice B.S →ₗ[ℤ] ℤ :=
    (((ν z).toAdd.comp e.symm.toAddMonoidHom).comp m).toIntLinearMap
  obtain ⟨b, hb⟩ := (LinearMap.IsPerfPair.bijective_right (latticePairing B.S)).surjective ψ
  let u := B.cocharacterCentralizerPoint b (baseUniformizerUnit F)
  have huv : ν u = ν (z ^ N) := by
    apply Multiplicative.toAdd.injective
    apply AddMonoidHom.ext
    intro χ
    change (IntegerValuation.rationalCharacterValuation (valuation F) Z u).toAdd χ = _
    rw [IntegerValuation.rationalCharacterValuation_apply,
      B.rationalCharacterEval_cocharacterCentralizerPoint, map_zpow, toAdd_zpow,
      orderUnits_baseUniformizerUnit, smul_eq_mul, mul_one]
    have hb' := LinearMap.congr_fun hb (BruhatTits.Cartan.characterRestriction s χ)
    change latticePairing B.S _ b = ψ _ at hb'
    rw [hb']
    have he : e.symm (m (BruhatTits.Cartan.characterRestriction s χ)) = N • χ := by
      apply e.injective
      rw [AddEquiv.apply_symm_apply, map_nsmul]
      apply Subtype.ext
      change N • (rationalCharacters.equivCharacterLattice B.S).symm
        (rationalCharacters.equivCharacterLattice B.S (characterRestrict s χ)) = _
      rw [AddEquiv.symm_apply_apply]
      rfl
    change (ν z).toAdd (e.symm (m _)) = (ν (z ^ N)).toAdd χ
    rw [he, map_nsmul, map_pow, toAdd_pow, AddMonoidHom.nsmul_apply]
  refine ⟨N, b, u⁻¹ * z ^ N, hindex.index_ne_zero, ?_, ?_⟩
  · rw [← IntegerValuation.rationalCharacterValuation_ker, MonoidHom.mem_ker, map_mul, map_inv]
    change (ν u)⁻¹ * ν (z ^ N) = 1
    exact inv_mul_eq_one.mpr huv
  · change z ^ N = u * (u⁻¹ * z ^ N)
    rw [mul_inv_cancel_left]

private theorem normOne_displacement_eq_zero (B : BuildingData F H) (A : BuildingData F G)
    (φ : G ⟶ H) (h : rationalPoints H) (x : B.Apartment)
    {z : rationalPoints A.centralizer.Z}
    (hz : z ∈ characterValuationKernel (valuation F) A.centralizer.Z)
    {w : TranslationSpace B.i}
    (hpow : ∀ r : ℕ, (rationalPoints.map (A.centralizer.j ≫ φ) z) ^ r •
      B.translatedApartmentMap h x = B.translatedApartmentMap h ((r : ℝ) • w +ᵥ x)) :
    w = 0 := by
  let := ValuativeRel.ofValuation (fixedFieldValued F).v
  let : (valuation F).Compatible := valuation_compatible F
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let J : Subgroup (rationalPoints H) :=
    ((characterValuationKernel (valuation F) A.centralizer.Z).map
      (rationalPoints.map A.centralizer.j)).map (rationalPoints.map φ)
  have hJ : IsAlgebraicallyBounded K H.X (J : Set (rationalPoints H)) := by
    simp only [J, Subgroup.coe_map]
    exact (centralizerNormOneBounded F G A).image_rationalPointsMap φ
  have hzJ : rationalPoints.map (A.centralizer.j ≫ φ) z ∈ J := by
    rw [rationalPoints.map_comp_apply]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hz)
  obtain ⟨d, hsmul, hapt, hret⟩ := retractionDistance F H B
  have hcommon := commonApartments F H B
  obtain ⟨metric, hdist, _, _, hiso⟩ :=
    IntegerValuationBuildingData.exists_metric_of_retractionDistance hcommon hsmul hapt hret
  let : MetricSpace B.ReducedBuilding := metric
  let : IsIsometricSMul (rationalPoints H) B.ReducedBuilding := hiso
  have hP : IsAlgebraicallyBounded K H.X (B.sharpFixer {x} : Set (rationalPoints H)) :=
    (oneStabilizerBounded_of_centralizer_of_zeroRootFiltration centralizerNormOneBounded
      zeroRootFiltrationBounded F H B (B.apartmentMap x)).mono (B.sharpFixer_le_oneStabilizer x)
  let y := B.translatedApartmentMap h x
  have hbounded := B.isBounded_image_smul_of_commonApartments hcommon x hP _ hJ y
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall y).mp hbounded
  let := B.rootDistanceFintype
  let : NormedAddCommGroup (TranslationSpace B.i) := RootTranslationMetric.normedAddCommGroup B.i
  let : NormedSpace ℝ (TranslationSpace B.i) := RootTranslationMetric.normedSpace B.i
  let : MetricSpace B.Apartment := B.rootMetricSpace
  have hnorm (r : ℕ) : (r : ℝ) * ‖w‖ ≤ R := by
    have hb := hR ⟨(rationalPoints.map (A.centralizer.j ≫ φ) z) ^ r, pow_mem hzJ r, rfl⟩
    rw [Metric.mem_closedBall] at hb
    change dist ((rationalPoints.map (A.centralizer.j ≫ φ) z) ^ r •
      B.translatedApartmentMap h x) (B.translatedApartmentMap h x) ≤ R at hb
    rw [hpow] at hb
    change dist (h • B.apartmentMap ((r : ℝ) • w +ᵥ x)) (h • B.apartmentMap x) ≤ R at hb
    rw [dist_smul, hdist, hapt, B.rootDistance_eq_dist, B.root_dist_eq_norm, vadd_vsub,
      norm_smul, Real.norm_eq_abs, Nat.abs_cast] at hb
    exact hb
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  obtain ⟨r, hr⟩ := exists_nat_gt (R / ‖w‖)
  exact (not_lt_of_ge (hnorm r)) ((div_lt_iff₀ hpos).mp hr)

private theorem translationAction_centralizer (B : BuildingData F G)
    (z : rationalPoints B.centralizer.Z) (t : TranslationSpace B.i) :
    translationAction B.i (B.centralizer.toNormalizer z) t = t := by
  induction t using Submodule.Quotient.induction_on with
  | H v =>
    rw [translationAction_mk]
    congr 1
    change normalizerAction B.i (B.centralizer.toNormalizer z) v = v
    have hz : ((B.centralizer.toNormalizer z : normalizerPoints B.i) : rationalPoints G) ∈
        centralizerPoints B.i := map_mem_centralizerPoints B.centralizer.isRepresentedBy z
    rw [normalizerAction_eq_one_of_mem_centralizerPoints B.i hz]
    rfl

/-- An injectively parametrized torus slice on which the normalizer acts
with its usual linear part admits a normalizer-equivariant affine
parametrization by the source apartment. -/
def UnramifiedNormalizerAffineStatement (A : BuildingData F G) (B : BuildingData F H) : Prop :=
  ∀ (φ : G ⟶ H) (h : rationalPoints H) (f : A.S ⟶ B.S) (x : B.Apartment)
    (L : TranslationSpace A.i →ₗ[ℝ] TranslationSpace B.i),
    CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso h).hom = A.i ≫ φ →
    L.comp (rootAnnihilator A.i).mkQ = (rootAnnihilator B.i).mkQ.comp (cocharacterMapReal f) →
    Function.Injective L →
    ∀ D : normalizerPoints A.i → TranslationSpace A.i,
    (∀ (n : normalizerPoints A.i) (t : TranslationSpace A.i),
      rationalPoints.map φ (n : rationalPoints G) • B.translatedApartmentMap h (L t +ᵥ x) =
      B.translatedApartmentMap h (L (D n + translationAction A.i n t) +ᵥ x)) →
    ∃ a : A.Apartment →ᵃ[ℝ] B.Apartment,
      a.linear = L ∧ Function.Injective a ∧
      (∀ (n : normalizerPoints A.i) (y : A.Apartment), B.translatedApartmentMap h (a (n • y)) =
        rationalPoints.map φ (n : rationalPoints G) • B.translatedApartmentMap h (a y)) ∧
      Set.range (fun y => B.translatedApartmentMap h (a y)) =
        Set.range (fun t => B.translatedApartmentMap h (L t +ᵥ x))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2900000 in
/-- Compare centralizer translations on bounded elements and on
cocharacters. A finite Weyl average then adjusts the base point. -/
theorem unramifiedNormalizerAffine (A : BuildingData F G) (B : BuildingData F H) :
    UnramifiedNormalizerAffineStatement A B := by
  classical
  intro φ h f x L hf hL hLinj D hD
  let P (t : TranslationSpace A.i) := B.translatedApartmentMap h (L t +ᵥ x)
  have hact (n : normalizerPoints A.i) (t : TranslationSpace A.i) :
      rationalPoints.map φ (n : rationalPoints G) • P t =
        P (D n + translationAction A.i n t) := hD n t
  have hP : Function.Injective P := fun t t' ht =>
    hLinj (vadd_right_cancel x (B.translatedApartmentMap_injective B.apartmentMap_injective h ht))
  have hDmul (n m : normalizerPoints A.i) : D (n * m) = D n + translationAction A.i n (D m) := by
    apply hP
    calc
      P (D (n * m)) = rationalPoints.map φ ((n * m : normalizerPoints A.i) : rationalPoints G) • P 0 := by
        simpa only [map_zero, add_zero] using (hact (n * m) 0).symm
      _ = rationalPoints.map φ (n : rationalPoints G) •
          (rationalPoints.map φ (m : rationalPoints G) • P 0) := by
        rw [Subgroup.coe_mul, map_mul, mul_smul]
      _ = P (D n + translationAction A.i n (D m)) := by
        rw [hact m 0, map_zero, add_zero, hact n]
  let x₀ := Classical.arbitrary A.Apartment
  let c (n : normalizerPoints A.i) := D n - (n • x₀ -ᵥ x₀)
  have hcmul (n m : normalizerPoints A.i) : c (n * m) = c n + translationAction A.i n (c m) := by
    change D (n * m) - ((n * m) • x₀ -ᵥ x₀) =
      (D n - (n • x₀ -ᵥ x₀)) + translationAction A.i n (D m - (m • x₀ -ᵥ x₀))
    rw [hDmul, apartment_displacement_mul A.apartment x₀ n m, map_sub]
    abel
  let δ (z : rationalPoints A.centralizer.Z) :=
    D (A.centralizer.toNormalizer z) - Submodule.Quotient.mk (A.translation z).toAdd
  have hcδ (z : rationalPoints A.centralizer.Z) : c (A.centralizer.toNormalizer z) = δ z := by
    simp only [c, δ]
    rw [A.isOmegaCompatible.smul_eq_vadd z x₀, vadd_vsub]
  have hδmul (a b : rationalPoints A.centralizer.Z) : δ (a * b) = δ a + δ b := by
    simp only [δ, map_mul, hDmul, translationAction_centralizer, toAdd_mul, Submodule.Quotient.mk_add]
    abel
  have hδone : δ 1 = 0 := by
    have h1 : δ 1 + δ 1 = δ 1 + 0 := by rw [add_zero, ← hδmul, mul_one]
    exact add_left_cancel h1
  have hδpow (z : rationalPoints A.centralizer.Z) (r : ℕ) : δ (z ^ r) = r • δ z := by
    induction r with
    | zero => rw [pow_zero, zero_smul, hδone]
    | succ r ih => rw [pow_succ, hδmul, ih, succ_nsmul]
  have hδlat (b : cocharacterLattice A.S) :
      δ (A.cocharacterCentralizerPoint b (baseUniformizerUnit F)) = 0 := by
    let π := baseUniformizerUnit F
    let z := A.cocharacterCentralizerPoint b π
    let w : V A.S := (-1 : ℝ) ⊗ₜ[ℤ] b
    have hn : rationalPoints.map φ (A.centralizer.toNormalizer z : rationalPoints G) =
        rationalPoints.map (A.i ≫ φ) (CocharacterUniformizer.cocharacterPoints K A.S b π) := by
      change rationalPoints.map φ (rationalPoints.map A.centralizer.j
        (rationalPoints.map A.centralizer.s (CocharacterUniformizer.cocharacterPoints K A.S b π))) = _
      rw [← rationalPoints.map_comp_apply A.centralizer.s A.centralizer.j, A.centralizer.comp_eq,
        rationalPoints.map_comp_apply]
    have e := hD (A.centralizer.toNormalizer z) 0
    rw [map_zero, zero_vadd, map_zero, add_zero, hn,
      B.cocharacterPoints_smul_translatedApartmentMap hf (order_baseUniformizerUnit F)] at e
    have hLw := LinearMap.congr_fun hL w
    change L (Submodule.Quotient.mk w) = Submodule.Quotient.mk (cocharacterMapReal f w) at hLw
    rw [← hLw] at e
    have hD' : D (A.centralizer.toNormalizer z) = Submodule.Quotient.mk w := (hP e).symm
    change D (A.centralizer.toNormalizer z) - Submodule.Quotient.mk (A.translation z).toAdd = 0
    rw [hD']
    simp only [z, π]
    rw [A.translation_cocharacterCentralizerPoint, order_baseUniformizerUnit, sub_self]
  have hδker (z : rationalPoints A.centralizer.Z)
      (hz : z ∈ characterValuationKernel (valuation F) A.centralizer.Z) : δ z = 0 := by
    have hν : A.translation z = 1 := by
      change z ∈ (IntegerValuation.centralizerTranslation (valuation F) A.centralizer.s
        A.centralizer.bijective).ker
      rwa [IntegerValuation.centralizerTranslation_ker]
    let n := A.centralizer.toNormalizer z
    let g := rationalPoints.map (A.centralizer.j ≫ φ) z
    have hg : rationalPoints.map φ (n : rationalPoints G) = g := by
      change rationalPoints.map φ (rationalPoints.map A.centralizer.j z) =
        rationalPoints.map (A.centralizer.j ≫ φ) z
      rw [rationalPoints.map_comp_apply]
    have hmove (t : TranslationSpace A.i) : g • P t = P (D n + t) := by
      have e := hact n t
      rw [hg] at e
      simp only [n, translationAction_centralizer] at e ⊢
      exact e
    have hpow (r : ℕ) : g ^ r • P 0 = P ((r : ℝ) • D n) := by
      induction r with
      | zero => rw [pow_zero, one_smul, Nat.cast_zero, zero_smul]
      | succ r ih => rw [pow_succ', mul_smul, ih, hmove, Nat.cast_succ, add_smul, one_smul, add_comm]
    have hpow' (r : ℕ) : g ^ r • B.translatedApartmentMap h x =
        B.translatedApartmentMap h ((r : ℝ) • L (D n) +ᵥ x) := by
      simpa only [P, map_zero, zero_vadd, map_smul] using hpow r
    have hzero := hLinj ((normOne_displacement_eq_zero B A φ h x hz hpow').trans (map_zero L).symm)
    change D n - Submodule.Quotient.mk (A.translation z).toAdd = 0
    rw [hν, toAdd_one, Submodule.Quotient.mk_zero, sub_zero]
    exact hzero
  have hcZ (z : rationalPoints A.centralizer.Z) : c (A.centralizer.toNormalizer z) = 0 := by
    rw [hcδ]
    obtain ⟨r, b, k, hr, hk, hzk⟩ := centralizer_lattice_power A z
    have e := hδpow z r
    rw [hzk, hδmul, hδlat, hδker k hk, zero_add, ← Nat.cast_smul_eq_nsmul ℝ] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hr)
  have hfiber (n m : normalizerPoints A.i)
      (hnm : (QuotientGroup.mk n : relativeWeylGroup A.i) = QuotientGroup.mk m) : c n = c m := by
    have hz : (m⁻¹ * n : normalizerPoints A.i) ∈
        (centralizerPoints A.i).subgroupOf (normalizerPoints A.i) := QuotientGroup.eq.mp hnm.symm
    rw [Subgroup.mem_subgroupOf, ← torusCentralizer_carrier_base, ← A.centralizer.isRepresentedBy.2] at hz
    change ∃ z : rationalPoints A.centralizer.Z, rationalPoints.map A.centralizer.j z =
      ((m⁻¹ * n : normalizerPoints A.i) : rationalPoints G) at hz
    obtain ⟨z, hz⟩ := hz
    have hnz : A.centralizer.toNormalizer z = m⁻¹ * n := Subtype.ext hz
    conv_lhs => rw [show n = m * (m⁻¹ * n) by group]
    rw [hcmul, ← hnz, hcZ, map_zero, add_zero]
  have := A.isConnectedReductive.finite_relativeWeylGroup A.i A.isMaximalSplitTorus
  let := Fintype.ofFinite (relativeWeylGroup A.i)
  let τ : TranslationSpace A.i := FiniteQuotientAffineComparison.average
    (QuotientGroup.mk' ((centralizerPoints A.i).subgroupOf (normalizerPoints A.i)))
    (QuotientGroup.mk'_surjective _) c
  have hτ (n : normalizerPoints A.i) : c n + translationAction A.i n τ = τ :=
    FiniteQuotientAffineComparison.average_spec _ _ (translationAction A.i) c hcmul hfiber n
  let a : A.Apartment →ᵃ[ℝ] B.Apartment :=
    { toFun := fun y => L ((y -ᵥ x₀) + τ) +ᵥ x
      linear := L
      map_vadd' := by
        intro y v
        rw [vadd_vsub_assoc, add_assoc, map_add, add_vadd] }
  refine ⟨a, rfl, ?_, ?_, ?_⟩
  · intro y y' hyy
    exact vsub_left_cancel (add_right_cancel (hLinj (vadd_right_cancel x hyy)))
  · intro n y
    change P ((n • y -ᵥ x₀) + τ) = rationalPoints.map φ (n : rationalPoints G) • P ((y -ᵥ x₀) + τ)
    have hy : n • y -ᵥ x₀ = translationAction A.i n (y -ᵥ x₀) + (n • x₀ -ᵥ x₀) := by
      rw [← vsub_add_vsub_cancel (n • y) (n • x₀) x₀]
      congr 1
      conv_lhs => rw [← vsub_vadd y x₀, KPApartmentData.smul_vadd]
      rw [vadd_vsub]
    rw [hact, hy, map_add]
    congr 1
    have hτ' : D n - (n • x₀ -ᵥ x₀) + translationAction A.i n τ = τ := hτ n
    calc translationAction A.i n (y -ᵥ x₀) + (n • x₀ -ᵥ x₀) + τ
        = translationAction A.i n (y -ᵥ x₀) + (n • x₀ -ᵥ x₀) +
            (D n - (n • x₀ -ᵥ x₀) + translationAction A.i n τ) := by rw [hτ']
      _ = D n + (translationAction A.i n (y -ᵥ x₀) + translationAction A.i n τ) := by abel
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z -ᵥ x₀) + τ, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(t - τ) +ᵥ x₀, ?_⟩
      change P ((((t - τ) +ᵥ x₀) -ᵥ x₀) + τ) = P t
      rw [vadd_vsub, sub_add_cancel]

end Langlands.Geometry.Building.MaximalUnramified
