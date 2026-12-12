import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMass
import Langlands.Covering.KazhdanPatterson.KPCoveredRadicalDescent
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport
import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization

/-! # Support of ordinary and covered integral star orbital functions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange (glCentralizer glCentralizer_eq_centralizer)
open CharZeroLocalField (residueChar residueChar_prime)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open QuotientIntegration TraceFormula Filter
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear (r + 1) F
local notation "K" => integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F)

private theorem mul_mem_of_right_mem_iff {L : Type*} [Group L]
    (J : Subgroup L) {x k : L} (hk : k ∈ J) : x * k ∈ J ↔ x ∈ J :=
  ⟨fun h => by simpa only [mul_inv_cancel_right] using J.mul_mem h (J.inv_mem hk),
    fun h => J.mul_mem h hk⟩

private theorem mul_mem_of_left_mem_iff {L : Type*} [Group L]
    (J : Subgroup L) {x k : L} (hk : k ∈ J) : k * x ∈ J ↔ x ∈ J :=
  ⟨fun h => by simpa only [inv_mul_cancel_left] using J.mul_mem (J.inv_mem hk) h,
    J.mul_mem hk⟩

section TestFunctions

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (ε : rootsOfUnity n F →* ℂˣ)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem kpCoveredIntegralUnitFunction_mul_lift (x : σ.Extension) (k : D.base) :
    kpCoveredIntegralUnitFunction σ D ε (x * D.lift k) = kpCoveredIntegralUnitFunction σ D ε x := by
  classical
  have hp : projection σ (x * D.lift k) = projection σ x * k.val := by rw [map_mul, D.projects]
  have he : projection σ (x * D.lift k) ∈ D.base ↔ projection σ x ∈ D.base := by
    rw [hp]
    exact mul_mem_of_right_mem_iff D.base.toSubgroup k.property
  by_cases hx : projection σ x ∈ D.base
  · have hxk := he.mpr hx
    let a : D.base := ⟨projection σ x, hx⟩
    have hb : (⟨projection σ (x * D.lift k), hxk⟩ : D.base) = a * k := Subtype.ext hp
    have hl : (x * D.lift k) * (D.lift (a * k))⁻¹ = x * (D.lift a)⁻¹ := by
      rw [map_mul]
      group
    rw [kpCoveredIntegralUnitFunction, dite_eq_left hxk, kpCoveredIntegralUnitFunction,
      dite_eq_left hx, hb]
    dsimp only
    rw [hl]
  · rw [kpCoveredIntegralUnitFunction, dite_eq_right (mt he.mp hx),
      kpCoveredIntegralUnitFunction, dite_eq_right hx]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem kpCoveredIntegralUnitFunction_lift_mul (x : σ.Extension) (k : D.base) :
    kpCoveredIntegralUnitFunction σ D ε (D.lift k * x) = kpCoveredIntegralUnitFunction σ D ε x := by
  classical
  have hp : projection σ (D.lift k * x) = k.val * projection σ x := by rw [map_mul, D.projects]
  have he : projection σ (D.lift k * x) ∈ D.base ↔ projection σ x ∈ D.base := by
    rw [hp]
    exact mul_mem_of_left_mem_iff D.base.toSubgroup k.property
  by_cases hx : projection σ x ∈ D.base
  · have hkx := he.mpr hx
    let a : D.base := ⟨projection σ x, hx⟩
    have hb : (⟨projection σ (D.lift k * x), hkx⟩ : D.base) = k * a := Subtype.ext hp
    have hz : projection σ (x * (D.lift a)⁻¹) = 1 := by
      rw [map_mul, map_inv, D.projects]
      exact mul_inv_cancel _
    have hcomm : Commute (D.lift k) (x * (D.lift a)⁻¹) :=
      Subgroup.mem_center_iff.mp (σ.ker_projection_le_center hz) (D.lift k)
    have hl : (D.lift k * x) * (D.lift (k * a))⁻¹ = x * (D.lift a)⁻¹ := by
      rw [map_mul]
      calc
        _ = (D.lift k * (x * (D.lift a)⁻¹)) * (D.lift k)⁻¹ := by group
        _ = _ := by rw [hcomm.eq, mul_inv_cancel_right]
    rw [kpCoveredIntegralUnitFunction, dite_eq_left hkx, kpCoveredIntegralUnitFunction,
      dite_eq_left hx, hb]
    dsimp only
    rw [hl]
  · rw [kpCoveredIntegralUnitFunction, dite_eq_right (mt he.mp hx),
      kpCoveredIntegralUnitFunction, dite_eq_right hx]

/-- The integral unit function is continuous in the topology induced by the local splitting. -/
theorem continuous_kpCoveredIntegralUnitFunction :
    @Continuous _ _ D.topology _ (kpCoveredIntegralUnitFunction σ D ε) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine continuous_of_openSubgroup_leftInvariant
    (show IsOpen (D.lift.range : Set σ.Extension) from D.isOpenEmbedding_lift.isOpen_range) ?_
  rintro _ ⟨k, rfl⟩ x
  exact kpCoveredIntegralUnitFunction_lift_mul σ D ε x k

end TestFunctions

section OrbitalFunctions

variable (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "τ" => κ.pointwiseMul (determinantTwist (r := r + 1) H c)

variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r + 1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

/-- The orbital function of the covered integral unit at the corrected star lift of `g`. -/
def kpCoveredIntegralStarOrbitFunction (g : G) : LeftQuotient (glCentralizer g) → ℂ :=
  coverOrbitFunction τ g (kpTwistedStarMap hn κ H c g) (fun x hx => by
    change x ∈ glCentralizer g at hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    exact commute_kpTwistedStarMap_of_commute_projection hn κ H c
      (by rw [projection_sectionMap]; exact hx))
    (kpCoveredIntegralUnitFunction τ D ε)

/-- The covered integral star orbital function is continuous. -/
theorem continuous_kpCoveredIntegralStarOrbitFunction (g : G) :
    Continuous (kpCoveredIntegralStarOrbitFunction hn κ H c D ε g) :=
  continuous_coverOrbitFunction τ D g (kpTwistedStarMap hn κ H c g) _
    (continuous_kpCoveredIntegralUnitFunction τ D ε)

/-- Right translation by the base of the splitting preserves the covered integral orbital function. -/
theorem kpCoveredIntegralStarOrbitFunction_rightTranslate (g : G) (k : D.base)
    (q : LeftQuotient (glCentralizer g)) :
    kpCoveredIntegralStarOrbitFunction hn κ H c D ε g (rightTranslate (glCentralizer g) k.val q) =
      kpCoveredIntegralStarOrbitFunction hn κ H c D ε g q := by
  induction q using Quotient.inductionOn with
  | h x =>
    let δ := kpTwistedStarMap hn κ H c g
    let f := kpCoveredIntegralUnitFunction τ D ε
    change f ((sectionMap τ (x * k.val))⁻¹ * δ * sectionMap τ (x * k.val)) =
      f ((sectionMap τ x)⁻¹ * δ * sectionMap τ x)
    have hp : projection τ (sectionMap τ x * D.lift k) = x * k.val := by
      rw [map_mul, projection_sectionMap, D.projects]
    rw [← hp, sectionMap_inv_mul_mul_eq_of_projection]
    have he : (sectionMap τ x * D.lift k)⁻¹ * δ * (sectionMap τ x * D.lift k) =
        (D.lift k)⁻¹ * ((sectionMap τ x)⁻¹ * δ * sectionMap τ x) * D.lift k := by group
    rw [he]
    change kpCoveredIntegralUnitFunction τ D ε _ = kpCoveredIntegralUnitFunction τ D ε _
    rw [kpCoveredIntegralUnitFunction_mul_lift, ← D.lift.map_inv k,
      kpCoveredIntegralUnitFunction_lift_mul]

end OrbitalFunctions

/-- The ordinary integral orbital function is continuous for the quotient topology. -/
theorem continuous_kpIntegralOrbitFunction (g : G) (hK : IsOpen (K : Set G)) :
    Continuous (twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction) := by
  rw [(leftQuotient_isOpenQuotientMap (glCentralizer g)).isQuotientMap.continuous_iff]
  have hf : Continuous (kpIntegralUnitFunction (F := F) (r := r + 1)) := by
    apply continuous_of_openSubgroup_leftInvariant hK
    intro k hk x
    classical
    unfold kpIntegralUnitFunction
    rw [mul_mem_of_left_mem_iff K hk]
  exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)

/-- An integral conjugation leaves the ordinary integral orbital function unchanged. -/
theorem kpIntegralOrbitFunction_rightTranslate (g k : G) (hk : k ∈ K)
    (q : LeftQuotient (glCentralizer g)) :
    twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction (rightTranslate (glCentralizer g) k q) =
      twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction q := by
  classical
  induction q using Quotient.inductionOn with
  | h x =>
    change kpIntegralUnitFunction ((x * k)⁻¹ * g * (x * k)) = kpIntegralUnitFunction (x⁻¹ * g * x)
    have he : (x * k)⁻¹ * g * (x * k) = k⁻¹ * (x⁻¹ * g * x) * k := by group
    unfold kpIntegralUnitFunction
    rw [he, mul_mem_of_right_mem_iff K hk, mul_mem_of_left_mem_iff K ((K).inv_mem hk)]

/-- The centralizer of an element also centralizes its finite-order topological Jordan part. -/
theorem glCentralizer_le_jordanPart {g s u : G}
    (h : IsTopologicalJordanDecomposition (residueChar F) g s u) :
    glCentralizer g ≤ glCentralizer s := by
  intro x hx
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  obtain ⟨m, hm, hpm, hs⟩ := h.2.2.1
  have ht := h.tendsto_part (residueChar_prime F).pos hm hpm hs
  have hclosed : IsClosed {y : G | x * y = y * x} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun j => (show Commute x g from hx).pow_right _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem glCentralizer_le_pow (s : G) (n : ℕ) : glCentralizer s ≤ glCentralizer (s ^ n) := by
  intro x hx
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  exact (show Commute x s from hx).pow_right n

/-- The centralizer of `g` centralizes every power of its finite-order part. -/
theorem glCentralizer_le_pow_jordanPart {g s u : G}
    (h : IsTopologicalJordanDecomposition (residueChar F) g s u) (n : ℕ) :
    glCentralizer g ≤ glCentralizer (s ^ n) :=
  (glCentralizer_le_jordanPart h).trans (glCentralizer_le_pow s n)

private theorem leftQuotientMap_mem_orbit_of_integral_conj
    (J : OpenSubgroup G) (hJ : J.toSubgroup = K) {g s u x : G} (hg : g ∈ K)
    (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hx : x⁻¹ * g * x ∈ K) {M : Subgroup G} (hM : glCentralizer s ≤ M) :
    leftQuotientMap M x ∈ compactOpenQuotientOrbit M J := by
  obtain ⟨z, hzs, -, k, hk, rfl⟩ := (kpIntegralJordanSupport (F := F) (r := r) g s u x hg h).mp hx
  have hz : z ∈ glCentralizer s := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact hzs
  have hkJ : k ∈ J := by
    change k ∈ J.toSubgroup
    rwa [hJ]
  exact ⟨k, hkJ, (leftQuotientMap_subgroup_mul _ ⟨z, hM hz⟩ k).symm⟩

/-- The ordinary integral orbital function is supported over the compact open orbit in
the quotient by the centralizer of the power of the finite-order part. -/
theorem kpIntegralOrbitFunction_support (J : OpenSubgroup G) (hJ : J.toSubgroup = K)
    {g s u : G} (hg : g ∈ K) (h : IsTopologicalJordanDecomposition (residueChar F) g s u) :
    Function.support (twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction) ⊆
      leftQuotientProjection (glCentralizer_le_pow_jordanPart h n) ⁻¹'
        compactOpenQuotientOrbit (glCentralizer (s ^ n)) J := by
  classical
  intro q hq
  induction q using Quotient.inductionOn with
  | h x =>
    change kpIntegralUnitFunction (x⁻¹ * g * x) ≠ 0 at hq
    change leftQuotientMap (glCentralizer (s ^ n)) x ∈ compactOpenQuotientOrbit (glCentralizer (s ^ n)) J
    have hx : x⁻¹ * g * x ∈ K := by
      by_contra hn
      exact hq (ite_eq_right hn)
    exact leftQuotientMap_mem_orbit_of_integral_conj J hJ hg h hx (glCentralizer_le_pow s n)

section CoveredSupport

variable (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "τ" => κ.pointwiseMul (determinantTwist (r := r + 1) H c)

/-- The covered integral orbital function has the same support bound, by applying the
Jordan support characterization to the `n`th power of the ordinary element. -/
theorem kpCoveredIntegralStarOrbitFunction_support
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r + 1) H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (hD : D.base.toSubgroup = K)
    {g s u : G} (hg : g ∈ K) (h : IsTopologicalJordanDecomposition (residueChar F) g s u) :
    Function.support (kpCoveredIntegralStarOrbitFunction hn κ H c D ε g) ⊆
      leftQuotientProjection (glCentralizer_le_pow_jordanPart h n) ⁻¹'
        compactOpenQuotientOrbit (glCentralizer (s ^ n)) D.base := by
  classical
  intro q hq
  induction q using Quotient.inductionOn with
  | h x =>
    let δx := (sectionMap τ x)⁻¹ * kpTwistedStarMap hn κ H c g * sectionMap τ x
    change kpCoveredIntegralUnitFunction τ D ε δx ≠ 0 at hq
    change leftQuotientMap (glCentralizer (s ^ n)) x ∈
      compactOpenQuotientOrbit (glCentralizer (s ^ n)) D.base
    have hx : projection τ δx ∈ D.base := by
      by_contra hneg
      exact hq (dite_eq_right hneg)
    have hπ : projection τ δx = x⁻¹ * g ^ n * x := by
      simp only [δx, map_mul, map_inv, projection_sectionMap, projection_kpTwistedStarMap]
    have hx' : x⁻¹ * g ^ n * x ∈ K := by
      change projection τ δx ∈ D.base.toSubgroup at hx
      rwa [hD, hπ] at hx
    exact leftQuotientMap_mem_orbit_of_integral_conj D.base hD ((K).pow_mem hg n) (h.pow n) hx' le_rfl

end CoveredSupport

end Langlands.KazhdanPatterson
