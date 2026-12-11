import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Group.OpenHomLeftQuotient
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Invariance of Cartan orbital integrals under the Cartan normalizer -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSubgroup 𝔥

private def zeroGroupConjInv (g : R.zeroGroup) : R.zeroGroup ≃ₜ* R.zeroGroup :=
  { toMulEquiv := (MulAut.conj g).symm
    continuous_toFun := by
      change Continuous fun x => g⁻¹ * x * g
      fun_prop
    continuous_invFun := by
      change Continuous fun x => g * x * g⁻¹
      fun_prop }

private def cartanConjEquiv (n : Subgroup.normalizer (H : Set R.zeroGroup)) : H ≃ₜ* H :=
  subgroupContinuousMulEquiv (zeroGroupConjInv (n : R.zeroGroup)) H H fun x => by
    change (n : R.zeroGroup)⁻¹ * x * n ∈ H ↔ x ∈ H
    exact (Subgroup.mem_normalizer_iff''.mp n.2 x).symm

/-- Each normalizer element preserves Cartan Haar measure. Its Cartan action has finite
order because the Cartan is abelian and the Weyl group is finite. -/
theorem map_cartanConj_eq_self (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (n : Subgroup.normalizer (H : Set R.zeroGroup)) (μH : Measure H) [μH.IsHaarMeasure] :
    Measure.map (R.cartanConj 𝔥 n) μH = μH := by
  let hI : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hR
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable hI h𝔥
  let m := Nat.card (R.cartanWeylGroup 𝔥)
  have hm : 0 < m := Nat.card_pos
  have hmem : (↑(n ^ m) : R.zeroGroup) ∈ H := by
    change n ^ m ∈ (H).subgroupOf (Subgroup.normalizer (H : Set R.zeroGroup))
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  have hpow : (R.cartanConj 𝔥 (n ^ m) : H → H) = id := by
    funext h
    apply Subtype.ext
    rw [coe_cartanConj, (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hmem h.2).inv_left.eq,
      mul_assoc, inv_mul_cancel, mul_one]
    rfl
  let : (Measure.map (R.cartanConj 𝔥 n) μH).IsHaarMeasure :=
    (cartanConjEquiv n).isHaarMeasure_map μH
  let c := haarScalarFactor (Measure.map (R.cartanConj 𝔥 n) μH) μH
  have hc : Measure.map (R.cartanConj 𝔥 n) μH = c • μH :=
    isMulLeftInvariant_eq_smul _ _
  have hmaps (k : ℕ) : μH.map (R.cartanConj 𝔥 (n ^ k)) = c ^ k • μH := by
    induction k with
    | zero =>
      simp only [pow_zero, one_smul]
      rw [show (R.cartanConj 𝔥 1 : H → H) = id from funext cartanConj_one, Measure.map_id]
    | succ k ih =>
      rw [pow_succ n, show (R.cartanConj 𝔥 (n ^ k * n) : H → H) =
        (R.cartanConj 𝔥 n : H → H) ∘ R.cartanConj 𝔥 (n ^ k) from funext (cartanConj_mul (n ^ k) n),
        ← Measure.map_map (continuous_cartanConj n).measurable
          (continuous_cartanConj (n ^ k)).measurable,
        ih, Measure.map_smul _ (continuous_cartanConj n).measurable.aemeasurable, hc, smul_smul,
        pow_succ]
  have hs := hmaps m
  rw [hpow, Measure.map_id] at hs
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hs' : c ^ m • μH = (1 : NNReal) • μH := by simpa only [one_smul] using hs.symm
  have hKscale := congrArg (fun η : Measure H => η K) hs'
  simp only [Measure.smul_apply, nnreal_smul_coe_apply] at hKscale
  have hscalar : c ^ m = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj (measure_pos_of_mem_nhds μH hK1).ne'
      hK.measure_lt_top.ne).mp hKscale
  rw [hc, (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ c) hm.ne').mp hscalar, one_smul]

/-- The Cartan orbital integral has the same value at conjugate Cartan elements
under the normalizer, with a fixed compatible quotient measure. -/
theorem cartanOrbitalIntegral_cartanConj (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (n : Subgroup.normalizer (H : Set R.zeroGroup))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    [IsMulRightInvariant μH] (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    (f : R.zeroGroup → ℂ) (h : H) :
    cartanOrbitalIntegral 𝔥 ν (R.cartanConj 𝔥 n h : R.zeroGroup) f =
      cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f := by
  let g : R.zeroGroup := n
  let e := zeroGroupConjInv g
  let eH := cartanConjEquiv n
  have hcomap : H = (H).comap e.toMonoidHom := Subgroup.ext fun x => by
    change x ∈ H ↔ g⁻¹ * x * g ∈ H
    exact Subgroup.mem_normalizer_iff''.mp n.2 x
  let eQ := leftQuotientHomeomorphOfOpenHom e.toMonoidHom H H hcomap e.continuous
    e.toHomeomorph.isOpenMap
    (fun y => ⟨e.symm y, by
      change y * (e (e.symm y))⁻¹ ∈ H
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact (H).one_mem⟩)
  have heQ (x : R.zeroGroup) : eQ (leftQuotientMap H x) = leftQuotientMap H (e x) := rfl
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : IsMulRightInvariant μ :=
    R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType 𝔸 G R hR) μ
  have hμ : Measure.map e μ = μ := by
    change Measure.map ((fun x : R.zeroGroup => x * g) ∘ fun x => g⁻¹ * x) μ = μ
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have hμH : Measure.map eH μH = μH := map_cartanConj_eq_self hR h𝔥 n μH
  let : IsMulRightInvariant (Measure.map eH μH) := isMulRightInvariant_map eH μH
  have hMap := isCompatible_map_equiv e H H eH (fun _ => rfl) eQ heQ μ μH ν hν
  have hEq : Measure.map eQ ν = ν := by
    have hMap' : IsCompatible H μ μH (Measure.map eQ ν) := by
      simpa only [hμ, hμH] using hMap
    exact hMap'.unique (R.isClosed_cartanSubgroup 𝔥) hν
  let h' := R.cartanConj 𝔥 n h
  let F := centralizingOrbitFunction H (h' : R.zeroGroup) f
  have hcentral (k : H) : H ≤ Subgroup.centralizer {(k : R.zeroGroup)} :=
    fun _ hy => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hy k.2).eq
  have htransport (q : LeftQuotient H) :
      centralizingOrbitFunction H (h : R.zeroGroup) f q =
        F (rightTranslate H g⁻¹ (eQ q)) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change centralizingOrbitFunction H (h : R.zeroGroup) f (leftQuotientMap H x) =
        F (rightTranslate H g⁻¹ (eQ (leftQuotientMap H x)))
      rw [heQ]
      change centralizingOrbitFunction H (h : R.zeroGroup) f (Quotient.mk _ x) =
        F (rightTranslate H g⁻¹ (Quotient.mk _ (e x)))
      rw [rightTranslate_mk, centralizingOrbitFunction_mk (hcentral h) f x]
      change f (x⁻¹ * (h : R.zeroGroup) * x) =
        centralizingOrbitFunction H (h' : R.zeroGroup) f (Quotient.mk _ (e x * g⁻¹))
      rw [centralizingOrbitFunction_mk (hcentral h') f (e x * g⁻¹)]
      congr 1
      change x⁻¹ * (h : R.zeroGroup) * x =
        (g⁻¹ * x * g * g⁻¹)⁻¹ * (g⁻¹ * (h : R.zeroGroup) * g) * (g⁻¹ * x * g * g⁻¹)
      group
  change (∫ q, F q ∂ν) = ∫ q, centralizingOrbitFunction H (h : R.zeroGroup) f q ∂ν
  simp_rw [htransport]
  calc
    _ = ∫ q, F (rightTranslate H g⁻¹ q) ∂ν :=
      ((hν.right_invariant g⁻¹).integral_comp
        (rightTranslate H g⁻¹).toMeasurableEquiv.measurableEmbedding F).symm
    _ = _ := by
      conv_lhs => rw [← hEq]
      exact integral_map_equiv (μ := ν) eQ.toMeasurableEquiv _

end Langlands.RealReductive.RealReductiveGroup
