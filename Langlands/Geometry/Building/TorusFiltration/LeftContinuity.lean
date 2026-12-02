import Langlands.Geometry.Building.TorusFiltration.DiscreteJumps

/-! # Left continuity of the minimal congruent torus filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F (SeparableClosure F)

/-- A finite product of intermediate fields is a projective module over the ground field. -/
local instance piIntermediateFieldProjective' {k L : Type u} [Field k] [Field L] [Algebra k L]
    {I : Type u} (D : I → IntermediateField k L) : Module.Projective k (∀ i, D i) :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace k _)

/-- The jump property for a Weil restriction from intermediate fields of a finite extension
`L` of `K` that embeds into `Ω` with image of the fields inside a finite Galois extension
`E` of `K` in `Ω`. -/
theorem weil_embedded_localGeometricCharacterCongruence_eq_of_ceil_eq
    {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L] (emb : L →ₐ[K] Ω)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    {I : Type u} [Fintype I] (D : I → IntermediateField K L)
    (hD : ∀ i, ∀ x ∈ D i, emb x ∈ E) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (huv : ⌈(u : ℝ) * Module.finrank K E⌉ = ⌈(v : ℝ) * Module.finrank K E⌉) :
    localGeometricCharacterCongruence F
        (WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, D i)) u =
      localGeometricCharacterCongruence F
        (WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, D i)) v := by
  have hfin : ∀ i, FiniteDimensional K ((D i).map emb) := fun i =>
    LinearEquiv.finiteDimensional ((D i).equivMap emb).toLinearEquiv
  have hD' : ∀ i, (D i).map emb ≤ E := fun i x hx => by
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map (S := D i)).mp hx
    exact hD i y hy
  exact localGeometricCharacterCongruence_eq_of_iso_weil F (fun i => (D i).map emb) E hD'
    (WeilProductRestriction.mapWeilGmIso emb D) hu hv huv

/-- Every homomorphism from an induced `K`-torus to `T` factors through an induced torus whose
geometric character congruences at positive depths only change at multiples of
`1 / [E_T : K]`, `E_T` the chosen splitting field of `T`. -/
theorem exists_factorization_ceil_eq (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (hT : IsTorus T.toGrp) {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (hS : IsInducedTorus S) (f : S ⟶ T) :
    ∃ (S'' : CommGroupScheme (Spec (CommRingCat.of K))) (_ : IsInducedTorus S'')
      (a : S ⟶ S'') (g : S'' ⟶ T), a ≫ g = f ∧
        ∀ u v : ℝ≥0, 0 < u → 0 < v →
          ⌈(u : ℝ) * splittingDegree F T hT⌉ = ⌈(v : ℝ) * splittingDegree F T hT⌉ →
          localGeometricCharacterCongruence F S'' u = localGeometricCharacterCongruence F S'' v := by
  classical
  let ET := (localTorusSplittingData F T hT).L
  let L₁ := (localTorusSplittingData F S hS.isTorus).L
  let L₀ : IntermediateField K Ω := L₁ ⊔ ET
  have hleT : ET ≤ L₀ := le_sup_right
  have hSL : IsSplitTorus (GaloisPointComparison.baseChanged K L₀ S.toGrp) :=
    WeilProductRestriction.isSplitTorus_of_le le_sup_left
      (localTorusSplittingData F S hS.isTorus).splits
  let B : IntermediateField K L₀ := IntermediateField.restrict hleT
  let eB : ET ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hleT
  have : IsGalois K B := (AlgEquiv.transfer_galois eB).mp inferInstance
  have hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap K B)).obj T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_algEquiv eB (localTorusSplittingData F T hT).splits
  obtain ⟨I, _, _, D, hDB, a, g, hag⟩ :=
    WeilProductRestriction.exists_factorization_of_isInducedTorus B hB hS hSL f
  exact ⟨_, WeilGm.isInducedTorus_pi_intermediateField K L₀ D, a, g, hag,
    fun u v hu hv huv =>
      weil_embedded_localGeometricCharacterCongruence_eq_of_ceil_eq F
        (IsScalarTower.toAlgHom K L₀ Ω) ET D
        (fun i x hx => (IntermediateField.mem_restrict hleT x).mp (hDB i hx)) hu hv huv⟩

/-! ### The induced-torus images -/

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)

omit [IsAffine T.X.left] in
/-- The induced-torus images at positive depths only change at multiples of `1 / [E_T : K]`. -/
theorem inducedTorusStandardImages_le_of_ceil_eq {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (huv : ⌈(u : ℝ) * splittingDegree F T hT⌉ = ⌈(v : ℝ) * splittingDegree F T hT⌉) :
    inducedTorusStandardImages F T u ≤ inducedTorusStandardImages F T v := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun f => ?_
  obtain ⟨S'', hS'', a, g, hag, hjump⟩ := exists_factorization_ceil_eq F T hT hS f
  rw [← hag]
  refine (map_rationalPoints_comp_le F a g _).trans
    ((Subgroup.map_mono (map_localGeometricCharacterCongruence_le F a u)).trans ?_)
  rw [hjump u v hu hv huv]
  exact le_iSup_of_le S'' (le_iSup_of_le hS'' (le_iSup_of_le g le_rfl))

omit [IsAffine T.X.left] in
/-- The image of the depth-one geometric character congruence of an induced torus lies in the
first congruence subgroup of the connected Néron model. -/
theorem map_localGeometricCharacterCongruence_one_le [IsAffine T.X.left]
    {S : CommGroupScheme (Spec (CommRingCat.of K))} (hS : IsInducedTorus S) (g : S ⟶ T) :
    (localGeometricCharacterCongruence F S 1).map
        (rationalPoints.map (CommGroupScheme.groupHom g)) ≤
      (connectedNeronModel F T hT).congruenceSubgroup := by
  have : IsAffine S.X.left := hS.isAffine
  let M := connectedNeronModel F S hS.isTorus
  have hM : M.congruenceSubgroup = localTorusFiltration F S hS.isTorus (0 + 1) :=
    inducedStandardCongruence F S hS 0 M (connectedNeronModel_isSmooth F S hS.isTorus)
      (connectedNeronModel_integralPoints F S hS.isTorus)
  rw [zero_add, localTorusFiltration_eq_geometric_of_induced F S hS one_pos] at hM
  rw [← hM]
  have h0 : M.integralPoints.map (rationalPoints.map (CommGroupScheme.groupHom g)) ≤
      (connectedNeronModel F T hT).integralPoints := by
    rw [connectedNeronModel_integralPoints, connectedNeronModel_integralPoints]
    exact map_localTorusFiltration_le F S hS.isTorus hT g 0
  obtain ⟨φ⟩ := exists_hom_of_map_integralPoints_le
    IntegralModel.smoothHomExtension F (connectedNeronModel_isSmooth F S hS.isTorus) rfl h0
  rintro _ ⟨_, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨rationalPoints.map φ.hom x, φ.map_mem_congruenceKernel hx,
    φ.integralPointMap_naturality x⟩

/-- Just below depth one the induced-torus images lie in the first congruence subgroup of the
connected Néron model. -/
theorem inducedTorusStandardImages_le_congruenceSubgroup {u : ℝ≥0} (hu : 0 < u)
    (hu1 : ⌈(u : ℝ) * splittingDegree F T hT⌉ = ⌈((1 : ℝ≥0) : ℝ) * splittingDegree F T hT⌉) :
    inducedTorusStandardImages F T u ≤ (connectedNeronModel F T hT).congruenceSubgroup := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun f => ?_
  obtain ⟨S'', hS'', a, g, hag, hjump⟩ := exists_factorization_ceil_eq F T hT hS f
  rw [← hag]
  refine (map_rationalPoints_comp_le F a g _).trans
    ((Subgroup.map_mono (map_localGeometricCharacterCongruence_le F a u)).trans ?_)
  rw [hjump u 1 hu one_pos hu1]
  exact map_localGeometricCharacterCongruence_one_le F T hT hS'' g

/-! ### Left continuity of the minimal congruent points -/

omit [IsAffine T.X.left] in
/-- The ceiling `⌈uN⌉` is constant on `((⌈rN⌉ - 1)/N, r]`. -/
theorem ceil_mul_eq_of_lt_of_le {N : ℕ} (hN : 0 < N) {r u : ℝ≥0}
    (hu : (((⌈(r : ℝ) * N⌉ : ℤ) : ℝ) - 1) / N < u) (hur : u ≤ r) :
    ⌈(u : ℝ) * N⌉ = ⌈(r : ℝ) * N⌉ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Int.ceil_eq_iff]
  constructor
  · rw [div_lt_iff₀ hN'] at hu
    exact hu
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hur) hN'.le).trans (Int.le_ceil _)

/-- Left continuity of the minimal congruent points at depths in `(0, 1]`. -/
theorem minimalCongruentPoints_exists_left_const_of_le_one {r : ℝ≥0} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    ∃ s < r, ∀ u : ℝ≥0, s < u → u ≤ r →
      minimalCongruentPoints F T hT u = minimalCongruentPoints F T hT r := by
  have hN := splittingDegree_pos F T hT
  have hN' : (0 : ℝ) < splittingDegree F T hT := by exact_mod_cast hN
  let t : ℝ := (((⌈(r : ℝ) * splittingDegree F T hT⌉ : ℤ) : ℝ) - 1) / splittingDegree F T hT
  have ht : t < r := by
    rw [div_lt_iff₀ hN']
    have := Int.ceil_lt_add_one ((r : ℝ) * splittingDegree F T hT)
    linarith
  refine ⟨⟨max t 0, le_max_right _ _⟩, ?_, fun u hsu hur => ?_⟩
  · change max t 0 < (r : ℝ)
    exact max_lt ht (by exact_mod_cast hr)
  have hsu' : max t 0 < (u : ℝ) := hsu
  have hu0 : 0 < u := by exact_mod_cast (le_max_right t 0).trans_lt hsu'
  have hceil := ceil_mul_eq_of_lt_of_le hN ((le_max_left t 0).trans_lt hsu') hur
  rcases lt_or_eq_of_le hr1 with hr1 | rfl
  · have hu1 : u < 1 := lt_of_le_of_lt hur hr1
    refine (minimalCongruentPoints_of_lt_one F T hT ⟨u, hu1⟩).trans
      (Eq.trans ?_ (minimalCongruentPoints_of_lt_one F T hT ⟨r, hr1⟩).symm)
    rw [minimalCongruentShallowSubgroup, minimalCongruentShallowSubgroup,
      ite_eq_right (show ((⟨u, hu1⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from hu0.ne'),
      ite_eq_right (show ((⟨r, hr1⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from hr.ne')]
    exact congrArg _ (le_antisymm (inducedTorusStandardImages_le_of_ceil_eq F T hT hu0 hr hceil)
      (inducedTorusStandardImages_le_of_ceil_eq F T hT hr hu0 hceil.symm))
  · by_cases hu1 : u = 1
    · rw [hu1]
    have hu1' : u < 1 := lt_of_le_of_ne hur hu1
    have h1 : minimalCongruentPoints F T hT 1 = (connectedNeronModel F T hT).congruenceSubgroup := by
      simpa using minimalCongruentPoints_pnat F T hT 1
    refine (minimalCongruentPoints_of_lt_one F T hT ⟨u, hu1'⟩).trans ?_
    rw [h1, minimalCongruentShallowSubgroup,
      ite_eq_right (show ((⟨u, hu1'⟩ : Set.Iio (1 : ℝ≥0)) : ℝ≥0) ≠ 0 from hu0.ne')]
    exact sup_eq_left.mpr (inducedTorusStandardImages_le_congruenceSubgroup F T hT hu0 hceil)

/-- Equal minimal congruent points at two depths stay equal after adding the same integer. -/
theorem minimalCongruentPoints_add_natCast_eq {u v : ℝ≥0}
    (h : minimalCongruentPoints F T hT u = minimalCongruentPoints F T hT v) (n : ℕ) :
    minimalCongruentPoints F T hT (u + n) = minimalCongruentPoints F T hT (v + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let M := minimalCongruentModel F T hT (u + n)
    have hu := minimalCongruentCongruence F T hT (u + n) M.val M.property.1 M.property.2.2
    have hv := minimalCongruentCongruence F T hT (v + n) M.val M.property.1
      (M.property.2.2.trans ih)
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← hu, ← hv]

/-- **Left continuity of the minimal congruent torus points.** For every depth `r > 0` there is
`s < r` with `T(K)ᵐᶜ_u = T(K)ᵐᶜ_r` for all `u ∈ (s, r]`. -/
theorem minimalCongruentPoints_exists_left_const {r : ℝ≥0} (hr : 0 < r) :
    ∃ s < r, ∀ u : ℝ≥0, s < u → u ≤ r →
      minimalCongruentPoints F T hT u = minimalCongruentPoints F T hT r := by
  have hc : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  let m := ⌈r⌉₊ - 1
  have hm1 : (m : ℝ≥0) + 1 = ⌈r⌉₊ := by
    have h : m + 1 = ⌈r⌉₊ := Nat.sub_add_cancel hc
    exact_mod_cast h
  have hmr : (m : ℝ≥0) < r := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ r from bot_le)
    rw [← hm1] at this
    exact lt_of_add_lt_add_right this
  have hrm : r ≤ m + 1 := hm1 ▸ Nat.le_ceil r
  obtain ⟨s', hs'r, hs'⟩ := minimalCongruentPoints_exists_left_const_of_le_one F T hT
    (tsub_pos_of_lt hmr) (tsub_le_iff_left.mpr hrm)
  refine ⟨s' + m, lt_tsub_iff_right.mp hs'r, fun u hsu hur => ?_⟩
  have hmu : (m : ℝ≥0) ≤ u := (le_add_self.trans_lt hsu).le
  have key := hs' (u - m) (lt_tsub_iff_right.mpr hsu) (tsub_le_tsub_right hur m)
  have := minimalCongruentPoints_add_natCast_eq F T hT key m
  rwa [tsub_add_cancel_of_le hmu, tsub_add_cancel_of_le hmr.le] at this

end Local

end Langlands.Geometry.Building
