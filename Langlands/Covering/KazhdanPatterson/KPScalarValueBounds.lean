import Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Spherical bounds for scalar values of genuine principal series -/

noncomputable section

open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation upperUnipotent)
open GeneralLinear.Iwasawa (torus)
open GeneralLinear.PositiveSpherical (ExponentCharacter maximalCompact iwasawaExponent spherical)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

variable (D) in
include hπ in
/-- The Iwasawa decomposition on the cover: every element is a product of the lifted upper
unipotent group, the lift of `π ^ λ` and an element over `GL_{m+1}(𝒪)`, where `λ` is the
Iwasawa exponent of the projection. -/
theorem exists_kpIwasawa (z : σ.Extension) :
    ∃ u ∈ kpWhittakerSubgroup σ D hn, ∃ k : σ.Extension, projection σ k ∈ maximalCompact F m ∧
      z = u * (torusLift σ π (iwasawaExponent hπ (projection σ z))).val * k := by
  obtain ⟨u, hu, k, hk, hg⟩ := GeneralLinear.Iwasawa.exists_eq_exponent
    (GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hπ) (projection σ z)
  let v := kpUpperUnipotentLift σ hn ⟨u, hu⟩
  let t := torusLift σ π (iwasawaExponent hπ (projection σ z))
  refine ⟨v, kpUpperUnipotentLift_mem σ D hn _, (v * t.val)⁻¹ * z, ?_,
    (mul_inv_cancel_left (v * t.val) z).symm⟩
  have hk' : projection σ ((v * t.val)⁻¹ * z) = k := by
    rw [map_mul, map_inv, map_mul, projection_kpUpperUnipotentLift, projection_torusLift]
    calc (u * torus π (iwasawaExponent hπ (projection σ z)))⁻¹ * projection σ z =
        (u * torus π (iwasawaExponent hπ (projection σ z)))⁻¹ *
          (u * torus π (iwasawaExponent hπ (projection σ z)) * k) := by
          rw [← hg]
      _ = k := by group
  rw [hk']
  exact hk

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- A representative of a right coset of the inducing subgroup in the covered torus. -/
def cosetRep (j : leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup) :
    leviPreimage (BlockShape.singletons (m + 1)) σ :=
  j.out⁻¹

/-- Every element of the covered torus is an element of the inducing subgroup times a coset
representative. -/
theorem exists_mul_cosetRep (t : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    ∃ (a : P.subgroup) (j : leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup),
      t = a * P.cosetRep j := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul P.subgroup t⁻¹
  refine ⟨h, QuotientGroup.mk t⁻¹, ?_⟩
  rw [cosetRep, hh]
  group

/-- The union of the translates of the preimage of `GL_{m+1}(𝒪)` by the coset
representatives. -/
def cosetCompact : Set σ.Extension :=
  ⋃ j : leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup,
    (fun k => ((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k) ''
      (projection σ ⁻¹' (maximalCompact F m : Set (GeneralLinear (m + 1) F)))

theorem mem_cosetCompact (j : leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup)
    {k : σ.Extension} (hk : projection σ k ∈ maximalCompact F m) :
    ((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k ∈
      P.cosetCompact :=
  Set.mem_iUnion.mpr ⟨j, k, hk, rfl⟩

theorem cosetCompact_nonempty : P.cosetCompact.Nonempty :=
  ⟨_, P.mem_cosetCompact (QuotientGroup.mk 1) (k := 1) (by rw [map_one]; exact one_mem _)⟩

include hn in
theorem finite_quotient :
    Finite (leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup) := by
  have := finiteIndex_of_isMaximalCommutative σ hn P.subgroup P.maximal
  infer_instance

include hn in
/-- The union of translates is compact. -/
theorem isCompact_cosetCompact :
    letI := D.topology
    IsCompact P.cosetCompact := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (m + 1) F) := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have := P.finite_quotient hn
  have hK : IsCompact (maximalCompact F m : Set (GeneralLinear (m + 1) F)) := by
    have h := GeneralLinear.isCompact_integralRange F (m + 1)
    rwa [GeneralLinear.Iwasawa.integralRange_succ] at h
  have hK' := isCompact_preimage_of_finite_ker (projection σ) D.continuous_projection
    D.isOpenMap_projection (projection_surjective σ) (finite_ker_projection_set σ hn) hK
  exact isCompact_iUnion fun j => hK'.image (continuous_const.mul continuous_id)

include hπ in
/-- Every element of the cover is `u a c` with `u` in the lifted upper unipotent group, `a` in
the inducing subgroup and `c = ρ_j k` in the compact union of translates, and the absolute
character relates `a` to the Iwasawa exponent. -/
theorem exists_decomposition (z : σ.Extension) :
    ∃ u ∈ kpWhittakerSubgroup σ D hn, ∃ (a : P.subgroup)
      (j : leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup) (k : σ.Extension),
      projection σ k ∈ maximalCompact F m ∧
      z = u * ((a : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) *
        (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k) ∧
      P.absCharacter hn a * P.absCharacter hn (P.cosetRep j) =
        P.exponentCharacter hn π (Multiplicative.ofAdd (iwasawaExponent hπ (projection σ z))) := by
  obtain ⟨u, hu, k, hk, hz⟩ := exists_kpIwasawa D hn hπ z
  obtain ⟨a, j, ht⟩ := P.exists_mul_cosetRep (torusLift σ π (iwasawaExponent hπ (projection σ z)))
  refine ⟨u, hu, a, j, k, hk, ?_, ?_⟩
  · rw [hz, ht]
    simp only [Subgroup.coe_mul, mul_assoc]
  · rw [← map_mul, ← ht]
    exact P.absCharacter_eq_exponentCharacter hn (projection_torusLift π _)

include hπ in
/-- The majorant: the absolute value of a scalar value is bounded by a multiple of the
spherical function of the exponent character. -/
theorem exists_enorm_scalarValue_le (f : letI := D.topology; (P.principalSeries hn).obj) :
    ∃ M : ℝ≥0, ∀ z : σ.Extension,
      ‖P.scalarValue hn f z‖ₑ ≤
        (M : ℝ≥0∞) * spherical hπ (P.exponentCharacter hn π) (projection σ z) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have := P.finite_quotient hn
  let : Fintype (leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup) := Fintype.ofFinite _
  obtain ⟨B, hB⟩ := (P.isCompact_cosetCompact hn).bddAbove_image
    (f := fun z => ‖P.scalarValue hn f z‖₊)
    (continuous_nnnorm.comp (P.continuous_scalarValue hn f)).continuousOn
  let R : ℝ≥0 := ∑ j, ((P.absCharacter hn (P.cosetRep j))⁻¹ : ℝ≥0ˣ)
  refine ⟨B * R, fun z => ?_⟩
  obtain ⟨u, hu, a, j, k, hk, hz, hA⟩ := P.exists_decomposition hn hπ z
  have hc : ‖P.scalarValue hn f
      (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k)‖₊ ≤ B :=
    hB ⟨_, P.mem_cosetCompact j hk, rfl⟩
  have hRj : (((P.absCharacter hn (P.cosetRep j))⁻¹ : ℝ≥0ˣ) : ℝ≥0) ≤ R :=
    Finset.single_le_sum (f := fun j => (((P.absCharacter hn (P.cosetRep j))⁻¹ : ℝ≥0ˣ) : ℝ≥0))
      (fun _ _ => zero_le) (Finset.mem_univ j)
  have ha : P.absCharacter hn a =
      P.exponentCharacter hn π (Multiplicative.ofAdd (iwasawaExponent hπ (projection σ z))) *
        (P.absCharacter hn (P.cosetRep j))⁻¹ :=
    eq_mul_inv_of_mul_eq hA
  have key : ‖P.scalarValue hn f z‖₊ ≤ B * R *
      (P.exponentCharacter hn π (Multiplicative.ofAdd (iwasawaExponent hπ (projection σ z))) :
        ℝ≥0) := by
    have hSz : ‖P.scalarValue hn f z‖₊ = (P.absCharacter hn a : ℝ≥0) * ‖P.scalarValue hn f
        (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k)‖₊ := by
      rw [hz]
      exact P.nnnorm_scalarValue_mul hn f hu a _
    rw [hSz, ha, Units.val_mul]
    calc _ ≤ (P.exponentCharacter hn π (Multiplicative.ofAdd
            (iwasawaExponent hπ (projection σ z))) : ℝ≥0) *
            (((P.absCharacter hn (P.cosetRep j))⁻¹ : ℝ≥0ˣ) : ℝ≥0) * B := by
          gcongr
      _ ≤ (P.exponentCharacter hn π (Multiplicative.ofAdd
            (iwasawaExponent hπ (projection σ z))) : ℝ≥0) * R * B := by
          gcongr
      _ = _ := by ring
  rw [enorm_eq_nnnorm, GeneralLinear.PositiveSpherical.spherical, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr key

include hπ in
/-- The minorant: if one scalar value is nonzero, the spherical function of the exponent
character is bounded by a multiple of a finite sum of absolute values of right translates of
that scalar value function. -/
theorem exists_spherical_le_sum (f : letI := D.topology; (P.principalSeries hn).obj)
    {y : σ.Extension} (hy : P.scalarValue hn f y ≠ 0) :
    ∃ (s : Finset σ.Extension) (M : ℝ≥0), ∀ z : σ.Extension,
      spherical hπ (P.exponentCharacter hn π) (projection σ z) ≤
        (M : ℝ≥0∞) * ∑ c ∈ s, ‖P.scalarValue hn f (z * c)‖ₑ := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have := P.finite_quotient hn
  let : Fintype (leviPreimage (BlockShape.singletons (m + 1)) σ ⧸ P.subgroup) := Fintype.ofFinite _
  have hS := P.continuous_scalarValue hn f
  let V : σ.Extension → Set σ.Extension := fun c => {z | P.scalarValue hn f (z * (c⁻¹ * y)) ≠ 0}
  have hV : ∀ c ∈ P.cosetCompact, V c ∈ nhds c := by
    intro c _
    refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_ne_fun (hS.comp (continuous_id.mul continuous_const)) continuous_const
    · change P.scalarValue hn f (c * (c⁻¹ * y)) ≠ 0
      rwa [mul_inv_cancel_left]
  obtain ⟨t, -, htK⟩ := (P.isCompact_cosetCompact hn).elim_nhds_subcover V hV
  let Φ : σ.Extension → ℝ≥0 := fun z => ∑ c ∈ t, ‖P.scalarValue hn f (z * (c⁻¹ * y))‖₊
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ fun c _ =>
      continuous_nnnorm.comp (hS.comp (continuous_id.mul continuous_const))
  obtain ⟨x₀, hx₀, hmin⟩ := (P.isCompact_cosetCompact hn).exists_isMinOn
    P.cosetCompact_nonempty hΦ.continuousOn
  have hpos : ∀ x ∈ P.cosetCompact, 0 < Φ x := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (htK hx)
    exact lt_of_lt_of_le (nnnorm_pos.mpr hxc)
      (Finset.single_le_sum (f := fun c => ‖P.scalarValue hn f (x * (c⁻¹ * y))‖₊)
        (fun _ _ => zero_le) hc)
  let δ := Φ x₀
  have hδ : 0 < δ := hpos x₀ hx₀
  let R : ℝ≥0 := ∑ j, (P.absCharacter hn (P.cosetRep j) : ℝ≥0)
  refine ⟨t.image fun c => c⁻¹ * y, R / δ, fun z => ?_⟩
  rw [Finset.sum_image fun c _ c' _ h => inv_injective (mul_right_cancel h)]
  obtain ⟨u, hu, a, j, k, hk, hz, hA⟩ := P.exists_decomposition hn hπ z
  have hcK := P.mem_cosetCompact j hk
  set c := ((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k
  have hΦz : Φ z = (P.absCharacter hn a : ℝ≥0) * Φ c := by
    simp only [Φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hz, mul_assoc (u * _) c]
    exact P.nnnorm_scalarValue_mul hn f hu a _
  have hδc : δ ≤ Φ c := hmin hcK
  have hRj : (P.absCharacter hn (P.cosetRep j) : ℝ≥0) ≤ R :=
    Finset.single_le_sum (f := fun j => (P.absCharacter hn (P.cosetRep j) : ℝ≥0))
      (fun _ _ => zero_le) (Finset.mem_univ j)
  have key : (P.exponentCharacter hn π
      (Multiplicative.ofAdd (iwasawaExponent hπ (projection σ z))) : ℝ≥0) ≤ R / δ * Φ z := by
    rw [← hA, Units.val_mul, hΦz]
    calc (P.absCharacter hn a : ℝ≥0) * (P.absCharacter hn (P.cosetRep j) : ℝ≥0)
        ≤ (P.absCharacter hn a : ℝ≥0) * R := by gcongr
      _ = R / δ * ((P.absCharacter hn a : ℝ≥0) * δ) := by
          field_simp
      _ ≤ R / δ * ((P.absCharacter hn a : ℝ≥0) * Φ c) := by
          gcongr
  rw [GeneralLinear.PositiveSpherical.spherical]
  simp only [enorm_eq_nnnorm]
  rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr key

/-- The genuine principal series has a function with a nonzero scalar value: its space of
Whittaker functionals has dimension the index of the inducing subgroup, which is nonzero. -/
theorem exists_scalarValue_ne_zero :
    ∃ (f : letI := D.topology; (P.principalSeries hn).obj) (y : σ.Extension),
      P.scalarValue hn f y ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  by_contra h
  simp only [not_exists, not_not] at h
  have hzero : ∀ f : (P.principalSeries hn).obj, f = 0 := fun f =>
    P.scalarValue_injective hn (funext fun y => (h f y).trans (h 0 y).symm)
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F
  obtain ⟨hfin, hrank⟩ := kpWhittakerDimension F m n σ D hn ε ψ P.subgroup P.maximal P.character
    P.continuous_character P.coefficient
  have hsub : Subsingleton (P.principalSeries hn).obj := ⟨fun f g => (hzero f).trans (hzero g).symm⟩
  have hfun : Subsingleton (kpWhittakerFunctionals σ D hn ψ
      (P.principalSeries hn).obj.representation) := by
    constructor
    intro ℓ ℓ'
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  have h0 : Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
      (P.principalSeries hn).obj.representation) = 0 := rank_subsingleton' _ _
  have hidx : (P.subgroup.index : Cardinal) = 0 := hrank.symm.trans h0
  exact hfin.index_ne_zero (by exact_mod_cast hidx)

end KPPrincipalSeriesCharacter

end Local

end Langlands.KazhdanPatterson
