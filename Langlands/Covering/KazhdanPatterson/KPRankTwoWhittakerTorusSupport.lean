import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionSupport
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFiniteFlat

/-! # Local finiteness of rational diagonal translates of the Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open Langlands.Global.Arithmetic.IdeleSUnits
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)
open KPRankTwoGaussExpansion RestrictedProductCocycleData
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

omit [NeZero n] in
/-- Near any point one can choose representatives lying in the lifted levels
off a fixed finite set. -/
theorem eventually_exists_kpRankTwoLift_mem_liftedLevel
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (g : E) :
    letI := D.adelicTopology
    ∃ B : Finset V, ∀ᶠ g' in 𝓝 g, ∃ x : D.RestrictedLocalCovers,
      D.coverMap x = g' ∧ ∀ v ∉ B, x v ∈ D.liftedLevel v := by
  let := D.adelicTopology
  obtain ⟨x, rfl⟩ := D.coverMap_surjective g
  have h := eventually_cofinite.mp (hOpen.and x.eventually)
  let B := h.toFinset
  have hB (v : V) (hv : v ∉ B) : IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
      x v ∈ D.liftedLevel v := by_contra fun hh => hv (h.mem_toFinset.mpr hh)
  let N (v : V) : Set (D.localCocycle v).Extension := if v ∈ B then Set.univ else D.liftedLevel v
  have hn (v : V) : IsOpen (N v) := by
    unfold N
    split_ifs with hv
    · exact isOpen_univ
    · exact (hB v hv).1
  have hl (v : V) : (D.liftedLevel v : Set (D.localCocycle v).Extension) ⊆ N v := by
    unfold N
    split_ifs <;> simp
  have hW := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _
    (RestrictedProduct.isOpen_coordinateBox N hn (Eventually.of_forall hl))
  have hx : x ∈ RestrictedProduct.coordinateBox N := by
    intro v
    by_cases hv : v ∈ B
    · simp [N, hv]
    · exact hl v (hB v hv).2
  refine ⟨B, ?_⟩
  filter_upwards [hW.mem_nhds ⟨x, hx, rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, rfl, fun v hv => by simpa [N, hv] using hy v⟩

variable {S : Finset (FinitePlace K)}

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
set_option maxHeartbeats 800000 in
theorem kpRankTwoWhittaker_unitExponent_pow
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (hpσ : ∀ γ, p (σ γ) = AdelicGL.rational K 2 γ)
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hyy : ∀ t, D.coverMap (y t) = σ (diagonalMatrixUnits K t))
    (t : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S)
    (ht : y t (.inl v) ∈ kpRankTwoWhittakerLocalTorus D S (.inl v)) (i : Fin 2) :
    ∃ z : Multiplicative ℤ, z ^ n = unitExponent K v (t i) := by
  let R := placeCompletion K (.inl v)
  let d : Fin 2 → Rˣ := fun i => Units.map (algebraMap K R).toMonoidHom (t i)
  have hp := kpAdelicGLEval_projection_coverMap D (y t) (.inl v)
  rw [hyy, hpσ, kpAdelicGLEval_rational_diagonalMatrixUnits] at hp
  obtain ⟨a, ha, he⟩ := (mem_localTorus_iff D S _ _).mp ht
  have had : d = a := diag_injective' _ (hp.trans he)
  subst a
  have h := (mem_coordinates_inl_of_not_mem (n := n) S hv d).mp ha i
  rw [MonoidHom.mem_ker] at h
  change Multiplicative.ofAdd ((Multiplicative.toAdd (kpLocalExponent v (d i)) : ℤ) : ZMod n) = 1 at h
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Multiplicative.ofAdd.injective h)
  refine ⟨Multiplicative.ofAdd z, ?_⟩
  rw [← kpLocalExponent_algebraMap]
  apply Multiplicative.toAdd.injective
  simp only [show Multiplicative.toAdd (Multiplicative.ofAdd z ^ n) = (n : ℤ) * z by simp]
  exact hz.symm

set_option maxHeartbeats 800000 in
/-- Away from finitely many places nonzero terms force the rational entries
into power Selmer groups. The resulting finite set of classes works on a
whole neighbourhood of the given argument. -/
theorem kpRankTwoWhittakerTensor_locallyFinite
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K 2 γ)
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hy : ∀ t, D.coverMap (y t) = σ (diagonalMatrixUnits K t))
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ)
    {f : E → ℂ} {P : ∀ v, (D.localCocycle v).Extension → ℂ}
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, P v (x v))
    (B : Finset V) (hP : ∀ v ∉ B, ∀ k ∈ D.liftedLevel v, P v k = 1)
    (hr : ∀ v ∉ B, ∀ g, ∀ k ∈ D.liftedLevel v, P v (g * k) = P v g)
    (hvan : ∀ v : FinitePlace K, v ∉ S → ∀ m ∈ kpLocalTorusPreimage D (.inl v),
      m ∉ kpRankTwoWhittakerLocalTorus D S (.inl v) → P (.inl v) m = 0) :
    letI := D.adelicTopology
    ∀ g : E, ∃ Q₀ : Set ((Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ),
      Q₀.Finite ∧ ∀ᶠ x in 𝓝 g, ∀ t : Fin 2 → Kˣ,
        f (σ (diagonalMatrixUnits K t) * x) ≠ 0 →
          (QuotientGroup.mk t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ) ∈ Q₀ := by
  let := D.adelicTopology
  intro g
  obtain ⟨B', hB'⟩ := eventually_exists_kpRankTwoLift_mem_liftedLevel D hOpen g
  let S₀ := S ∪ (B ∪ B').preimage Sum.inl Sum.inl_injective.injOn
  refine ⟨QuotientGroup.map _ _ (MonoidHom.id _) hle ''
      (QuotientGroup.mk' (torusScalarPowerSubgroup (U := Kˣ) 0 n 2) ''
        {t : Fin 2 → Kˣ | (∀ i j, t i / t j ∈ powerSelmer K n S₀) ∧
          ∀ i, t i ^ ((2 : ℤ) - 1 + 2 * 2 * 0) ∈ powerSelmer K n S₀}),
    (finite_image_mk_torusScalarPowerSubgroup (NeZero.ne n) S₀ 0 2).image _, ?_⟩
  filter_upwards [hB']
  rintro _ ⟨x, rfl, hx⟩ t ht
  rw [← hy t, ← map_mul, hf] at ht
  have hs (i : Fin 2) : t i ∈ powerSelmer K n S₀ := by
    rw [mem_powerSelmer_iff]
    intro v hv
    simp only [S₀, Finset.mem_union, Finset.mem_preimage, not_or] at hv
    refine kpRankTwoWhittaker_unitExponent_pow D hσ y hy t hv.1 ?_ i
    by_contra hnt
    have hp := kpAdelicGLEval_projection_coverMap D (y t) (.inl v)
    rw [hy, hσ, kpAdelicGLEval_rational_diagonalMatrixUnits] at hp
    apply ht
    refine finprod_eq_zero _ (.inl v) ?_ (finite_mulSupport_of_eq_one_off P B.finite_toSet hP _)
    rw [RestrictedProduct.mul_apply, hr _ hv.2.1 _ _ (hx _ hv.2.2)]
    exact hvan v hv.1 _ ⟨_, hp⟩ hnt
  refine ⟨QuotientGroup.mk t, ⟨t, ⟨fun i j => div_mem (hs i) (hs j), ?_⟩, rfl⟩, rfl⟩
  simpa only [show (2 : ℤ) - 1 + 2 * 2 * 0 = 1 by norm_num, zpow_one] using hs

end Langlands.KazhdanPatterson
