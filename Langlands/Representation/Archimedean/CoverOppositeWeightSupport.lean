import Langlands.Representation.Archimedean.CoverOppositeWeightFiniteness

/-!
# Support of the opposite weight

An ambient factorization with nonzero compression determinant forces a compact
limit in the centralizer of the chosen split exponential.
-/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura Topology
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "q" => P.regularUnit
local notation "B" => convergentConjugationSubalgebra P.regularUnit

/-- Ambient regularity means that the centralizer of the split exponential in
the ambient algebra centralizes the whole split component. -/
def IsAmbientRegular : Prop :=
  ∀ x : 𝔸, Commute (q : 𝔸) x → ∀ H ∈ P.splitPart, Commute H x

private theorem commute_regularUnit_of_compact_mem_convergent (k : R.maximalCompact)
    (hk : (R.toUnits (k : G) : 𝔸) ∈ B) :
    Commute (q : 𝔸) (R.toUnits (k : G) : 𝔸) := by
  let u := R.toUnits (k : G)
  have hd : R.dagger.units u = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact Units.ext ((R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property)
  obtain ⟨z, hz⟩ :=
    mem_convergentConjugationSubalgebra.mp (unit_inv_mem_convergentConjugationSubalgebra hk)
  have hpow (j : ℕ) : R.dagger.units (q ^ j) = q ^ j := by
    apply Units.ext
    rw [AlgebraInvolution.units_val, Units.val_pow_eq_pow_val, involution_apply_pow,
      P.dagger_coe_regularUnit]
  have he (j : ℕ) :
      R.dagger (unitConjugation (q ^ j)⁻¹ (↑u⁻¹ : 𝔸)) =
        unitConjugation ((q⁻¹) ^ j)⁻¹ (u : 𝔸) := by
    simp only [inv_pow, inv_inv, unitConjugation_apply, R.dagger.apply_mul,
      ← AlgebraInvolution.units_val, R.dagger.units_inv, hpow, hd, mul_assoc]
  have hu : (u : 𝔸) ∈ convergentConjugationSubalgebra q⁻¹ := by
    refine ⟨R.dagger z, ?_⟩
    have ht := (R.dagger.linear.continuous_of_finiteDimensional.tendsto z).comp hz
    change Tendsto (fun j => R.dagger (unitConjugation (q ^ j)⁻¹ (↑u⁻¹ : 𝔸)))
      atTop (𝓝 (R.dagger z)) at ht
    simpa only [he] using ht
  have h := unitConjugation_eq_self_of_convergent_both R.dagger R.dagger_isPositive
    P.dagger_coe_regularUnit hk hu
  calc
    (q : 𝔸) * (u : 𝔸) = unitConjugation q (u : 𝔸) * (q : 𝔸) := by
      rw [unitConjugation_apply, mul_assoc ((q : 𝔸) * (u : 𝔸)), Units.inv_mul, mul_one]
    _ = (u : 𝔸) * (q : 𝔸) := by rw [h]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "a" => P.coverA p P.regularElement
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "χ" => P.coverOppositeCompactCoordinate p hp hP

private theorem exists_coverCompactCoordinate_cluster_mem_convergent (k : K)
    (hk : P.coverCompactOppositeWeight p k ≠ 0) :
    ∃ l : K, MapClusterPt l atTop (fun j : ℕ => κ (a ^ j * (k : E))) ∧
      (R.toUnits (p l) : 𝔸) ∈ B := by
  let u := R.toUnits.comp p
  have ha : u a = q := by
    change R.toUnits (p (R.coverExp p P.regularLie)) = q
    rw [R.project_coverExp p hp, R.toUnits_exp]
    rfl
  have hd : (P.oppositeCompression (↑(u k)⁻¹ : 𝔸)).det ≠ 0 := by
    intro hz
    apply hk
    change (P.oppositeCompression (↑(u k)⁻¹ : 𝔸)).det ^ 2 = 0
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  obtain ⟨n, b, hkb, hn, hb⟩ :=
    P.exists_convergent_factor_of_det_oppositeCompression_inv_ne_zero (u k) hd
  let v (j : ℕ) := q ^ j * n * (q ^ j)⁻¹
  have hv : Tendsto v atTop (𝓝 1) := by
    apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    have ht := (mem_contractionSpace.mp hn).add_const (1 : 𝔸)
    have he (j : ℕ) : (v j : 𝔸) = unitConjugation ((q⁻¹) ^ j)⁻¹ ((n : 𝔸) - 1) + 1 := by
      rw [map_sub, unitConjugation_one, sub_add_cancel, inv_pow, inv_inv]
      rfl
    simpa only [Function.comp_def, Units.val_one, he, zero_add] using ht
  let c (j : ℕ) := κ (a ^ j * (k : E))
  have hb' (j : ℕ) : (↑((v j)⁻¹ * u (c j)) : 𝔸) ∈ B := by
    obtain ⟨l, X, z, h⟩ := P.exists_coverKAN p hp hP (a ^ j * (k : E))
    have hc : c j = l := by
      change κ (a ^ j * (k : E)) = l
      rw [h, P.coverCompactCoordinate_coverKAN p hp hP]
    let d := u (P.coverA p X) * u z
    have hdu : u (a ^ j * (k : E)) = u l * d := by
      rw [h, map_mul, map_mul, mul_assoc]
    have hduB : (d : 𝔸) ∈ B :=
      (B).mul_mem
        (P.coe_mem_convergentConjugationSubalgebra_of_parabolic
          (P.coverA_mem_coverContractingParabolic p hp X))
        (P.coe_mem_convergentConjugationSubalgebra_of_parabolic
          (P.coverN_le_coverContractingParabolic p hp z.property))
    have hvj : v j * (q ^ j * b) = u (a ^ j * (k : E)) := by
      simp only [v, map_mul, map_pow, ha, hkb, mul_assoc, inv_mul_cancel_left]
    have he : (v j)⁻¹ * u l = q ^ j * b * d⁻¹ := by
      rw [← mul_inv_cancel_right (u l) d, ← mul_assoc, ← hdu, ← hvj,
        inv_mul_cancel_left]
    rw [hc, he, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact (B).mul_mem ((B).mul_mem ((B).pow_mem
      (mem_convergentConjugationSubalgebra_of_commute (Commute.refl (q : 𝔸))) j) hb)
      (unit_inv_mem_convergentConjugationSubalgebra hduB)
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨l, _, hl⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := c) (by simp)
  let L : Filter ℕ := atTop ⊓ comap c (𝓝 l)
  have : NeBot L := neBot_inf_comap_iff_map.mpr (by
    rw [inf_comm]
    exact hl)
  have hc : Tendsto c L (𝓝 l) := tendsto_comap.mono_left inf_le_right
  have hu : Continuous (fun x : K => u x) :=
    (R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous).comp continuous_subtype_val
  have ht := (hv.mono_left (show L ≤ atTop from inf_le_left)).inv.mul ((hu.tendsto l).comp hc)
  have hlim : Tendsto (fun j => (↑((v j)⁻¹ * u (c j)) : 𝔸)) L (𝓝 (u l : 𝔸)) := by
    simpa only [Function.comp_def, inv_one, one_mul] using
      (Units.continuous_val.tendsto _).comp ht
  exact ⟨l, hl, (B).toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    hlim (Eventually.of_forall hb')⟩

private theorem mk_mem_range_coverOpposite_of_levi_translate {k : K} {g : E}
    (hg : p g ∈ P.leviSubgroup)
    (h : QuotientGroup.mk (κ (g * (k : E))) ∈ Set.range χ) :
    QuotientGroup.mk k ∈ Set.range χ := by
  obtain ⟨Y, hY⟩ := h
  have hq : g ∈ P.coverContractingParabolic p :=
    P.leviUnits_le_parabolicUnits (P.toUnits_mem_leviUnits_iff.mpr hg)
  have he := congrArg (P.coverCompactQuotientMap p) hY
  rw [coverOppositeCompactCoordinate, P.coverCompactQuotientMap_coverCompactCoordinate p hp hP,
    P.coverCompactQuotientMap_coverCompactCoordinate p hp hP, QuotientGroup.eq] at he
  have hn : R.coverExp p (Y : R.lieAlgebra) ∈ P.oppositePair.coverN p :=
    Subgroup.subset_closure ⟨Y, Y.property, rfl⟩
  have hgi : p g⁻¹ ∈ P.oppositePair.leviSubgroup := by
    rw [map_inv]
    exact P.leviSubgroup.inv_mem hg
  have hc := P.oppositePair.conj_mem_coverN_of_project_mem_levi p hp
    (P.isMinimalParabolicPair_oppositePair hP) hgi hn
  obtain ⟨Z, hZ⟩ := (P.oppositePair.mem_coverN_iff_exists_coverExp_of_minimal p hp
    (P.isMinimalParabolicPair_oppositePair hP)).mp hc
  refine ⟨Z, (P.coverCompactQuotientHomeomorph p hp hP).injective ?_⟩
  change P.coverCompactQuotientMap p (χ Z) = P.coverCompactQuotientMap p (QuotientGroup.mk k)
  rw [coverOppositeCompactCoordinate, P.coverCompactQuotientMap_coverCompactCoordinate p hp hP,
    P.coverCompactQuotientMap_mk, hZ, QuotientGroup.eq]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    (P.coverContractingParabolic p).mul_mem ((P.coverContractingParabolic p).inv_mem hq) he

/-- At an ambient-regular point, the nonzero set of the determinant weight
maps into the open opposite chart of the compact quotient. -/
theorem mk_mem_range_coverOppositeCompactCoordinate_of_weight_ne_zero
    (hr : P.IsAmbientRegular) (k : K) (hk : P.coverCompactOppositeWeight p k ≠ 0) :
    QuotientGroup.mk k ∈ Set.range χ := by
  obtain ⟨l, hl, hB⟩ := P.exists_coverCompactCoordinate_cluster_mem_convergent p hp hP k hk
  have hcomm := P.commute_regularUnit_of_compact_mem_convergent ⟨p l, l.property⟩ hB
  have hlM : (l : E) ∈ P.coverM p := by
    change p l ∈ P.zeroLeviSubgroup
    rw [P.zeroLeviSubgroup_eq_inf_of_minimal hP]
    exact ⟨P.toUnits_mem_leviUnits_iff.mp
      ⟨⟨p l, rfl⟩, fun H hH => (hr _ hcomm H hH).symm⟩, l.property⟩
  have hlq : (QuotientGroup.mk l : P.CoverCompactQuotient p) = QuotientGroup.mk (1 : K) := by
    symm
    rw [QuotientGroup.eq, inv_one, one_mul]
    exact hlM
  have hlU : QuotientGroup.mk l ∈ Set.range χ := by
    rw [hlq]
    refine ⟨0, ?_⟩
    unfold coverOppositeCompactCoordinate
    rw [Submodule.coe_zero, R.coverExp_zero p hp]
    exact congrArg QuotientGroup.mk (P.coverCompactCoordinate_compact p hp hP 1)
  have hU : IsOpen (Set.range χ) := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).isOpen_range
  obtain ⟨j, hj⟩ := (hl.frequently
    ((hU.preimage QuotientGroup.continuous_mk).mem_nhds hlU)).exists
  exact P.mk_mem_range_coverOpposite_of_levi_translate p hp hP
    (g := a ^ j) (by
      rw [map_pow]
      exact P.leviSubgroup.pow_mem (P.project_coverA_mem_leviSubgroup p hp P.regularElement) j) hj

end Langlands.RealReductive.ParabolicPair
