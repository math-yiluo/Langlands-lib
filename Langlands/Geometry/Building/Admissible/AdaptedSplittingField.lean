import Langlands.Geometry.Building.Admissible.AdaptedUpstairsFixedPoint
import Langlands.Geometry.Building.Admissible.FiniteUnramifiedExtensionValuation
import Langlands.Geometry.Building.Admissible.SplitAdaptedFixedPoint
import Langlands.Geometry.Building.Kottwitz.NormalizedValuationProof
import Langlands.Geometry.Building.Kottwitz.ValuationAutomorphismInvariance
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.QuasiSplitBoundedApartmentExistence
import Langlands.Geometry.Building.UnramifiedCentralizerNormOneBoundednessReduction
import Langlands.Geometry.Building.UnramifiedZeroRootFiltrationBoundedReduction
import Langlands.GroupScheme.Rational.HenselianDiscreteQuasiSplitProof
import Langlands.GroupScheme.Torus.FiniteSeparableSplitting
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure

/-! # Splitting fields and building data for the adapted-point construction -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj IntermediateField
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

private theorem exists_pos_pow_of_equiv {k : Type u} [Field k]
    (v w : Valuation k (WithZero (Multiplicative ℤ)))
    (hv : Function.Surjective v) (hw : w.IsEquiv v) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : k, w x = v x ^ e := by
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (1 : ℤ))
  have hπv : 1 < v π := by simp [hπ]
  have hπw : 1 < w π := by
    rw [← map_one w]
    exact hw.lt_iff_lt.mpr (by simpa only [map_one] using hπv)
  have hπ0 : w π ≠ 0 := (zero_lt_one.trans hπw).ne'
  have hlog : 0 < WithZero.log (w π) := by
    rw [← WithZero.log_one (M := ℤ)]
    exact (WithZero.log_lt_log one_ne_zero hπ0).mpr hπw
  let e := (WithZero.log (w π)).toNat
  have he : (e : ℤ) = WithZero.log (w π) := Int.toNat_of_nonneg hlog.le
  have he' : 0 < e := by omega
  refine ⟨e, he', fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, he'.ne']
  have hxv := v.ne_zero_iff.mpr hx
  have hvalue : w x = w (π ^ WithZero.log (v x)) := by
    apply hw.eq_iff.mpr
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_one, WithZero.exp_log hxv]
  calc
    w x = w π ^ WithZero.log (v x) := hvalue.trans (map_zpow₀ _ _ _)
    _ = WithZero.exp (WithZero.log (v x) * (e : ℤ)) := by
      rw [he, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log hπ0]
    _ = v x ^ e := by
      rw [mul_comm, ← nsmul_eq_mul, WithZero.exp_nsmul, WithZero.exp_log hxv]

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

private theorem exists_fourth_or_add_root {E M : Type u} [Field E] [Field M]
    [Algebra E M] [IsSepClosed M] {π : E} (hπ : π ≠ 0) :
    ∃ q : M, q ^ 4 = algebraMap E M π ∨ q ^ 4 + q = algebraMap E M π := by
  have hdeg4 : (0 : ℕ) < 4 := by decide
  by_cases h4 : (4 : E) = 0
  · let p : Polynomial E := Polynomial.X ^ 4 + (Polynomial.X - Polynomial.C π)
    have hdegree : p.degree = (4 : ℕ) := by
      dsimp only [p]
      rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      refine (Polynomial.degree_sub_le _ _).trans_lt ?_
      rw [max_lt_iff, Polynomial.degree_X_pow, Polynomial.degree_X]
      exact ⟨by norm_num, Polynomial.degree_C_le.trans_lt (by norm_num)⟩
    have hder : p.derivative = 1 := by
      dsimp only [p]
      rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, show ((4 : ℕ) : E) = 0 from h4,
        Polynomial.C_0, zero_mul, sub_zero, zero_add]
    have hsep : p.Separable := by
      rw [Polynomial.separable_def, hder]
      exact isCoprime_one_right
    obtain ⟨q, hq⟩ := IsSepClosed.exists_aeval_eq_zero M p
      (by rw [hdegree]; norm_num) hsep
    refine ⟨q, Or.inr ?_⟩
    have hq' : q ^ 4 + (q - algebraMap E M π) = 0 := by simpa [p] using hq
    exact sub_eq_zero.mp (by simpa only [add_sub_assoc] using hq')
  · let p : Polynomial E := Polynomial.X ^ 4 - Polynomial.C π
    have hsep : p.Separable := Polynomial.separable_X_pow_sub_C π (by exact_mod_cast h4) hπ
    obtain ⟨q, hq⟩ := IsSepClosed.exists_aeval_eq_zero M p
      (by rw [show p.degree = (4 : ℕ) from Polynomial.degree_X_pow_sub_C hdeg4 π]; norm_num) hsep
    exact ⟨q, Or.inl (sub_eq_zero.mp (by simpa [p] using hq))⟩

private theorem valuation_fourth_of_eq {L : Type u} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {q π : L}
    (hπ : 1 < v π) (h : q ^ 4 = π ∨ q ^ 4 + q = π) :
    v q ^ 4 = v π := by
  rcases h with h | h
  · rw [← map_pow, h]
  · have hq : 1 < v q := by
      by_contra! hq
      apply not_le_of_gt hπ
      rw [← h]
      apply (v.map_add _ _).trans
      rw [map_pow]
      exact max_le (pow_le_one₀ zero_le hq) hq
    have hlt : v q < v q ^ 4 := by
      simpa only [pow_one] using (pow_lt_pow_right₀ hq (by decide : 1 < (4 : ℕ)))
    have hsum := v.map_add_eq_of_lt_left (x := q ^ 4) (y := q)
      (by simpa only [map_pow] using hlt)
    rw [h, map_pow] at hsum
    exact hsum.symm

/-- Every finite intermediate field admits a finite Galois enlargement in which its
nonzero elements have orders divisible by four. The order constraint is expressed
on the elements fixed by the subgroup of the enlarged field fixing the original field. -/
theorem exists_galois_refinement_with_divisible_order
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ (L : IntermediateField K Ω) (hEL : E ≤ L)
      (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (v : Valuation L (WithZero (Multiplicative ℤ))) (_ : Function.Surjective v)
      (e : ℕ) (_ : 0 < e),
      (∀ a : K, v (algebraMap K L a) = valuation F a ^ e) ∧
      (∀ (σ : L ≃ₐ[K] L) (c : Lˣ),
        IntegerValuation.order v (Units.map σ.toMonoidHom c) = IntegerValuation.order v c) ∧
      ∀ c : L, c ≠ 0 → (∀ σ ∈ (IntermediateField.restrict hEL).fixingSubgroup, σ c = c) →
        ∃ n : ℤ, IntegerValuation.additiveOrder v c = (((4 * n : ℤ) : ℝ) : WithTop ℝ) := by
  obtain ⟨w, ⟨hW, hw⟩, _⟩ := Kottwitz.normalizedIntermediateValuation_existsUnique F E
  obtain ⟨π, hπ⟩ := hw (WithZero.exp (1 : ℤ))
  have hπ0 : π ≠ 0 := w.ne_zero_iff.mp (by rw [hπ]; exact WithZero.exp_ne_zero)
  obtain ⟨q, hq⟩ := exists_fourth_or_add_root (M := Ω) hπ0
  let J : IntermediateField K Ω := E ⊔ K⟮q⟯
  let L := IntermediateField.normalClosure K J Ω
  have : FiniteDimensional K J := inferInstanceAs (FiniteDimensional K (↑(E ⊔ K⟮q⟯)))
  have : FiniteDimensional K L := inferInstanceAs
    (FiniteDimensional K (IntermediateField.normalClosure K J Ω))
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  have : IsGalois K L := ⟨⟩
  have hJL : J ≤ L := IntermediateField.le_normalClosure J
  have hEL : E ≤ L := (show E ≤ J from le_sup_left).trans hJL
  have hqJ : q ∈ J := (show K⟮q⟯ ≤ J from le_sup_right)
    (IntermediateField.mem_adjoin_simple_self K q)
  let qL : L := ⟨q, hJL hqJ⟩
  let πL : L := IntermediateField.inclusion hEL π
  have hqL : qL ^ 4 = πL ∨ qL ^ 4 + qL = πL := by
    rcases hq with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  obtain ⟨v, ⟨hV, hv⟩, _⟩ := Kottwitz.normalizedIntermediateValuation_existsUnique F L
  have hbase := hV.comap (algebraMap K L)
  rw [Kottwitz.intermediateValuation_comap_algebraMap F L] at hbase
  obtain ⟨e, he0, he⟩ := exists_pos_pow_of_equiv (valuation F) _ (valuation_surjective F)
    (hbase.trans (valuation_isEquiv F).symm)
  have hcomp : (intermediateValuation F L).comap
      (IntermediateField.inclusion hEL).toRingHom = intermediateValuation F E := by
    ext a
    rfl
  have hval := hV.comap (IntermediateField.inclusion hEL).toRingHom
  rw [hcomp] at hval
  obtain ⟨d, hd0, hd⟩ := exists_pos_pow_of_equiv w _ hw (hval.trans hW.symm)
  have hd' (a : E) : v (IntermediateField.inclusion hEL a) = w a ^ d := hd a
  have hπL : v πL = WithZero.exp (d : ℤ) := by
    change v (IntermediateField.inclusion hEL π) = _
    rw [hd', hπ, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  have hπLgt : 1 < v πL := by
    rw [hπL, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact_mod_cast hd0
  have hd4 : (d : ℤ) = 4 * WithZero.log (v qL) := by
    have h := congrArg WithZero.log (hπL.symm.trans (valuation_fourth_of_eq v hπLgt hqL).symm)
    rw [WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at h
    exact h
  refine ⟨L, hEL, inferInstance, inferInstance, v, hv, e, he0, he, ?_, ?_⟩
  · intro σ c
    have h := hV.eq_iff.mpr (intermediateValuation_conjugate F L σ (c : L))
    simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.coe_map]
    exact congrArg (fun z : WithZero (Multiplicative ℤ) => ((-WithZero.log z : ℤ) : ℝ)) h
  · intro c hc hfix
    have hcE : c ∈ IntermediateField.restrict hEL := by
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hEL)]
      exact (IntermediateField.mem_fixedField_iff _ c).mpr hfix
    change c ∈ Set.range (IntermediateField.inclusion hEL) at hcE
    obtain ⟨a, rfl⟩ := hcE
    refine ⟨-(WithZero.log (v qL) * WithZero.log (w a)), ?_⟩
    change IntegerValuation.additiveOrder v ((Units.mk0 _ hc : Lˣ) : L) = _
    rw [IntegerValuation.additiveOrder_unit, IntegerValuation.order,
      IntegerValuation.orderUnits_toAdd, Units.val_mk0, hd', WithZero.log_pow, nsmul_eq_mul, hd4]
    have hInt : -(4 * WithZero.log (v qL) * WithZero.log (w a)) =
        4 * -(WithZero.log (v qL) * WithZero.log (w a)) := by ring
    exact congrArg (fun z : ℤ => ((z : ℝ) : WithTop ℝ)) hInt

set_option maxHeartbeats 600000 in
/-- The centralizer of the displayed maximal split torus is a self-centralizing
maximal torus. This uses quasi-splitness over the maximal unramified field. -/
theorem exists_centralizer_torus_for_adapted
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (B : BuildingData F G) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (t : T.toGrp ⟶ G)
      (s : B.S ⟶ T), CommGroupScheme.groupHom s ≫ t = B.i ∧ IsTorus T.toGrp ∧
        IsClosedSubgroup t ∧ torusCentralizer t = SubgroupFunctor.range t ∧
        torusCentralizer B.i = SubgroupFunctor.range t := by
  have hqs := isQuasiSplit F B.isConnectedReductive
  have hZ := hqs.isTorus_of_represents_maximalSplitTorusCentralizer
      B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  let T : CommGroupScheme (Spec (CommRingCat.of K)) :=
    { B.centralizer.Z with comm := hZ.isCommMonObj }
  let t : T.toGrp ⟶ G := B.centralizer.j
  let s : B.S ⟶ T := Additive.ofMul B.centralizer.s
  have hs : CommGroupScheme.groupHom s ≫ t = B.i := B.centralizer.comp_eq
  have htc : IsClosedSubgroup t := B.centralizer.isClosedSubgroup
  have hrep : SubgroupFunctor.range t = torusCentralizer B.i :=
    B.centralizer.isRepresentedBy.2
  refine ⟨T, t, s, hs, hZ, htc, le_antisymm ?_ (range_le_torusCentralizer t), hrep.symm⟩
  rw [hrep]
  exact torusCentralizer_le_of_factor t B.i (CommGroupScheme.groupHom s) hs

set_option maxHeartbeats 600000 in
/-- Two tori split together over a finite Galois intermediate field of the
separable closure of the local field. -/
theorem exists_common_finiteGalois_splitting
    (T T' : GroupScheme (Spec (CommRingCat.of K))) (hT : IsTorus T) (hT' : IsTorus T') :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      IsSplitTorus (baseChanged K L T) ∧ IsSplitTorus (baseChanged K L T') := by
  have : QuasiCompact T.X.hom := hT.quasiCompact
  have : QuasiSeparated T.X.hom := hT.quasiSeparated
  have : QuasiCompact T'.X.hom := hT'.quasiCompact
  have : QuasiSeparated T'.X.hom := hT'.quasiSeparated
  have hsplit : IsSplitTorus (baseChanged K Ω T) :=
    toriAreSplit_of_isSepClosed Ω _ (hT.baseChange_of_isAlgebraic K Ω T)
  have hsplit' : IsSplitTorus (baseChanged K Ω T') :=
    toriAreSplit_of_isSepClosed Ω _ (hT'.baseChange_of_isAlgebraic K Ω T')
  obtain ⟨E, hE⟩ := hsplit.exists_finiteIntermediateField_of_algebraic K Ω T
  obtain ⟨E', hE'⟩ := hsplit'.exists_finiteIntermediateField_of_algebraic K Ω T'
  let J : IntermediateField K Ω := E.1 ⊔ E'.1
  have : FiniteDimensional K E.1 := E.2
  have : FiniteDimensional K E'.1 := E'.2
  have : FiniteDimensional K J := inferInstanceAs
    (FiniteDimensional K (↑(E.1 ⊔ E'.1 : IntermediateField K Ω)))
  let L := IntermediateField.normalClosure K J Ω
  have : FiniteDimensional K L := inferInstanceAs
    (FiniteDimensional K (IntermediateField.normalClosure K J Ω))
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  have : IsGalois K L := ⟨⟩
  have hJL : J ≤ L := IntermediateField.le_normalClosure J
  exact ⟨L, inferInstance, inferInstance,
    WeilProductRestriction.isSplitTorus_of_le ((show E.1 ≤ J from le_sup_left).trans hJL) hE,
    WeilProductRestriction.isSplitTorus_of_le ((show E'.1 ≤ J from le_sup_right).trans hJL) hE'⟩

variable (L : Type u) [Field L] [Algebra (inertiaFixedField F) L]
    [FiniteDimensional (inertiaFixedField F) L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) [ValuativeRel L] [v.Compatible]
    {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom]

set_option maxHeartbeats 600000 in
/-- Over the finite extension, norm-one stabilizers are bounded by the
centralizer character-unit bound and the depth-zero root filtration bounds. -/
theorem isAlgebraicallyBounded_oneStabilizer_of_extension
    {e : ℕ} (he : ∀ a : inertiaFixedField F,
      v (algebraMap (inertiaFixedField F) L a) = valuation F a ^ e)
    (hv : Function.Surjective v) (B : IntegerValuationBuildingData v G)
    (x : B.ReducedBuilding) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    IsAlgebraicallyBounded L G.X (B.oneStabilizer x : Set (rationalPoints G)) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion B.centralizer.j.hom.hom.left := B.centralizer.isClosedSubgroup
  let : IsAffine B.centralizer.Z.X.left := isAffine_of_isAffineHom B.centralizer.j.hom.hom.left
  obtain ⟨hH, hres⟩ := valuationSubring_henselian_and_residue_isAlgClosed_of_pow F L v e he
  have hqs := henselianDiscreteQuasiSplit L v hv hH hres G B.isConnectedReductive
  have hZ := hqs.isTorus_of_represents_maximalSplitTorusCentralizer
    B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  have hb : IsAlgebraicallyBounded L B.centralizer.Z.X
      (characterValuationKernel v B.centralizer.Z : Set (rationalPoints B.centralizer.Z)) := by
    refine (isAlgebraicallyBounded_characterUnitLocus_of_pow F L v e he
      B.centralizer.Z hZ).mono ?_
    intro p hp
    exact mem_characterValuationKernel.mp hp
  exact B.isAlgebraicallyBounded_oneStabilizer (hb.image_rationalPointsMap B.centralizer.j)
    (B.isAlgebraicallyBounded_filtration_of_quasiSplit
      quasiSplitIntegerBoundedApartmentExistence hv hH hqs) x

end MaximalUnramified

end Langlands.Geometry.Building
