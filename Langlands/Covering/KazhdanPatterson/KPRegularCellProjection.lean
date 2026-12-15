import Langlands.Covering.KazhdanPatterson.KPRegularCellMatch
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
import Langlands.Covering.KazhdanPatterson.CoverCartanLattice

/-! # Tame coefficient projection on regular elementary cells -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Hecke.TestFunction HarmonicAnalysis CharZeroLocalField Conductor Filter
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap inl projection_inl)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

section Group
variable {L A : Type*} [Group L] [CommGroup A] [TopologicalSpace L] [IsTopologicalGroup L]
  {n p : ℕ} (σ : CentralTwoCocycle L A) (D : LocalSplitData (projection σ))
  (K : OpenSubgroup L)

/-- Conjugation of a split element with contracting coprime powers stays
in the split subgroup whenever its projection stays in the base subgroup. -/
theorem conj_mem_liftSubgroup_of_coprime (hK : K.toSubgroup ≤ D.base.toSubgroup)
    (hA : ∀ a : A, a ^ n = 1) (hnp : n.Coprime p) {x : σ.Extension}
    (hx : x ∈ D.liftSubgroup K)
    (ht : Tendsto (fun j : ℕ => projection σ x ^ (p ^ j)) atTop (𝓝 1))
    (g : σ.Extension) (hg : projection σ (g⁻¹ * x * g) ∈ K) :
    g⁻¹ * x * g ∈ D.liftSubgroup K := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  have hl : Tendsto (fun j : ℕ => x ^ (p ^ j)) atTop (𝓝 1) := by
    obtain ⟨k, rfl⟩ := ((D.mem_liftSubgroup_iff K x).mp hx).1
    have hk : Tendsto (fun j : ℕ => k ^ (p ^ j)) atTop (𝓝 1) := by
      apply tendsto_subtype_rng.mpr
      rw [D.projects] at ht
      exact ht
    simpa only [Function.comp_def, map_pow, map_one] using
      (D.isOpenEmbedding_lift.continuous.tendsto 1).comp hk
  have hc : Tendsto (fun j : ℕ => (g⁻¹ * x * g) ^ (p ^ j)) atTop (𝓝 1) := by
    have e (i : ℕ) : (g⁻¹ * x * g) ^ i = g⁻¹ * x ^ i * g := by
      simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := i))
    simpa only [e, mul_one, inv_mul_cancel] using
      (show Tendsto (fun j : ℕ => g⁻¹ * x ^ (p ^ j) * g) atTop (𝓝 (g⁻¹ * 1 * g)) from
        (tendsto_const_nhds.mul hl).mul tendsto_const_nhds)
  obtain ⟨z, hz, he⟩ := D.exists_projection_eq_of_mem K hK hg
  apply (pow_mem_openSubgroup_iff_of_tendsto_coprime (D.liftOpenSubgroup K) hnp hc).mp
  rw [pow_eq_kpNthPowerLift σ hA, ← he, ← pow_eq_kpNthPowerLift σ hA]
  exact pow_mem hz n

end Group

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

theorem kpRegularCell_conj_mem (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (a : T) {x : σ.Extension} (hx : x ∈ D.liftSubgroup I)
    (g : σ.Extension) (he : g = kpNthPowerLift σ n (diagonalUnits a))
    (hg : projection σ (g⁻¹ * x * g) ∈ I) : g⁻¹ * x * g ∈ D.liftSubgroup I := by
  obtain ⟨m, hm, j, hj, heq⟩ := ((B).mem_leviCongruenceSubgroup_iff F _).mp
    (D.projection_mem_of_mem_liftSubgroup I hx)
  have hmI : m ∈ I := (show principalLevelSubgroup F r 0 ⊓ (B).leviSubgroup F ≤
    (B).leviCongruenceSubgroup F from le_sup_left) hm
  obtain ⟨u, hu, eu⟩ := D.exists_projection_eq_of_mem I hD hmI
  have hc : Commute g u := by
    rw [he]
    apply pow_commute_of_commute_projection
    rw [projection_sectionMap, eu]
    obtain ⟨b, hb⟩ := exists_diagonal_of_mem_singletons_leviSubgroup F hm.2
    rw [show m = diagonalUnits b from Units.ext (by rw [diagonalUnits_val]; exact hb)]
    exact (Commute.all a b).map diagonalUnits
  have ht : Tendsto (fun i : ℕ => projection σ (u⁻¹ * x) ^ (residueChar F ^ i)) atTop (𝓝 1) := by
    rw [map_mul, map_inv, eu, heq, inv_mul_cancel_left]
    rw [principalLevelSubgroup, pow_one] at hj
    obtain ⟨y, hy, rfl⟩ := hj
    exact tendsto_residueChar_powers_of_reduction_eq_one y hy
  have h := conj_mem_liftSubgroup_of_coprime σ D I hD (fun z => Subtype.ext z.property) hnp
    (mul_mem (inv_mem hu) hx) ht g
  rw [← mul_assoc, hc.inv_left.inv_right.eq, mul_assoc, mul_assoc] at h
  rw [mul_assoc] at hg ⊢
  have hw := h (by rw [map_mul, map_inv, eu]; exact (I).mul_mem ((I).inv_mem hmI) hg)
  simpa only [mul_inv_cancel_left] using (D.liftSubgroup I).mul_mem hu hw

/-- In tame degree, the split double coset projects injectively. No order
condition on the valuations of the diagonal entries is needed here. -/
theorem kpCoveredRegularCell_injOn (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (a : T) :
    Set.InjOn (projection σ) (kpCoveredRegularCell σ D a) := by
  let t := kpNthPowerLift σ n (diagonalUnits a)
  intro x hx y hy he
  obtain ⟨l, hl, w, hw, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨q, hq, u, hu, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  have h : projection σ (t⁻¹ * (q⁻¹ * l) * t) = projection σ (u * w⁻¹) := by
    calc
      _ = projection σ (t⁻¹ * q⁻¹ * (l * t * w) * w⁻¹) := by congr 1; group
      _ = projection σ (t⁻¹ * q⁻¹ * (q * t * u) * w⁻¹) := by rw [map_mul, map_mul, he, ← map_mul, ← map_mul]
      _ = _ := by congr 1; group
  have ht := kpRegularCell_conj_mem σ D hD hnp a (mul_mem (inv_mem hq) hl) t rfl
    (h.symm ▸ D.projection_mem_of_mem_liftSubgroup I (mul_mem hu (inv_mem hw)))
  have heq := D.injOn_projection_liftSubgroup I ht (mul_mem hu (inv_mem hw)) h
  change l * t * w = q * t * u
  calc
    _ = q * t * (t⁻¹ * (q⁻¹ * l) * t) * w := by group
    _ = _ := by rw [heq]; group

theorem kpCoveredRegularCell_translate (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (ho : Odd n) {a : T}
    (ha : StrictMono (fun i => v (a i : F))) (x : G) (z : rootsOfUnity n F) :
    inl σ z * kpNthPowerLift σ n x ∈ kpCoveredRegularCell σ D a ↔
      z = 1 ∧ x ∈ kpRegularCell a := by
  constructor
  · intro h
    have hp := kpCoveredRegularCell_projection σ D h
    rw [map_mul, projection_inl, one_mul, projection_kpNthPowerLift] at hp
    have hx := (pow_mem_kpRegularCell_iff ha ho.pos).mp hp
    have he := kpCoveredRegularCell_injOn σ D hD hnp a h
      ((kpNthPowerLift_mem_regularCell σ D ho hD ha).mpr hx) (by rw [map_mul, projection_inl, one_mul])
    have he' : inl σ z = 1 := mul_right_cancel (he.trans (one_mul _).symm)
    exact ⟨congrArg (fun y : σ.Extension => y.left) he', hx⟩
  rintro ⟨rfl, hx⟩
  rw [map_one, one_mul]
  exact (kpNthPowerLift_mem_regularCell σ D ho hD ha).mpr hx

open HarmonicAnalysis.Distribution
variable [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ)

/-- The coefficient sum on the split cell, using counting measure. -/
def kpProjectedRegularCellTest (a : T) : letI := D.topology; SchwartzBruhat σ.Extension := by
  letI := D.topology
  letI := D.isTopologicalGroup
  exact (Fintype.card (rootsOfUnity n F) : ℂ) •
    antiGenuineProjection (inl σ) ε (kpCoveredRegularCellTest σ D a)

theorem kpProjectedRegularCellTest_anti (a : T) : letI := D.topology
    IsAntiGenuine (inl σ) ε (kpProjectedRegularCellTest σ D ε a) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  intro z y
  change (Fintype.card (rootsOfUnity n F) : ℂ) *
    antiGenuineProjection (inl σ) ε (kpCoveredRegularCellTest σ D a) _ =
    _ * ((Fintype.card (rootsOfUnity n F) : ℂ) *
      antiGenuineProjection (inl σ) ε (kpCoveredRegularCellTest σ D a) y)
  rw [isAntiGenuine_antiGenuineProjection, mul_left_comm]

theorem kpProjectedRegularCellTest_power (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (ho : Odd n) {a : T}
    (ha : StrictMono (fun i => v (a i : F))) (x : G) : letI := D.topology
    kpProjectedRegularCellTest σ D ε a (kpNthPowerLift σ n x) =
      kpCoveredRegularCellTest σ D a (kpNthPowerLift σ n x) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  change (Fintype.card (rootsOfUnity n F) : ℂ) *
    antiGenuineProjection (inl σ) ε (kpCoveredRegularCellTest σ D a) (kpNthPowerLift σ n x) = _
  rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  intro z _ hz
  have h : inl σ z * kpNthPowerLift σ n x ∉ kpCoveredRegularCell σ D a :=
    fun he => hz ((kpCoveredRegularCell_translate σ D hD hnp ho ha x z).mp he).1
  change _ * ((kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
    (kpCoveredRegularCell σ D a).indicator (fun _ => (1 : ℂ)) (inl σ z * kpNthPowerLift σ n x)) = _
  rw [Set.indicator_of_notMem h, mul_zero, mul_zero]

/-- Tame odd degree permits simultaneous anti-genuine matching on the strict cells. -/
theorem kpProjectedRegularCellMatch (hn : (n : F) ≠ 0) (ho : Odd n)
    (hnp : n.Coprime (residueChar F)) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    letI := D.topology
    KPStarOrbitalMatch hn κ H c (kpRegularCellTest a) (kpProjectedRegularCellTest _ D ε a) := by
  let _ := D.topology
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x _
  rw [kpTwistedStarMap_eq_power_of_odd hn ho, kpProjectedRegularCellTest_power _ D ε hD hnp ho ha,
    kpRegularCellTest_normalized ha]
  exact kpCoveredRegularCellTest_normalized _ D ho hD ha x

end Langlands.KazhdanPatterson
