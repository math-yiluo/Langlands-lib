import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa
import Langlands.Representation.Jacquet.LocalizationExactnessProof

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Finite

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

private theorem finite_sum_of_jacquet_zero [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (hs : IsSmooth ρ) (U : Subgroup G)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups U) (x : V)
    (hx : Jacquet.mk ρ U x = 0) :
    ∃ (I : Type) (_ : Fintype I) (u : I → U), (∃ i, ρ (u i) x = x) ∧
      ∑ i, ρ (u i) x = 0 := by
  classical
  have hr := (Jacquet.mk_eq_zero ρ U x).mp hx
  rw [← Jacquet.Localization.relations_one] at hr
  obtain ⟨K, hK, hk⟩ := (Jacquet.Localization.mem_relations_iff_compact U hU 1 ρ x).mp hr
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let σ := (ρ.comp U.subtype).comp K.subtype
  have hs' : IsSmooth σ := isSmooth_comp K.subtype continuous_subtype_val
    (isSmooth_comp U.subtype continuous_subtype_val hs)
  have hz : Compact.averageMap σ hs' ⊤ isCompact_univ x = 0 := by
    apply (Compact.averageMap_eq_zero_iff _ _ _ _ _).mpr
    have hk' : x ∈ Representation.Coinvariants.ker σ := by
      change x ∈ Jacquet.Localization.relations (ρ.comp U.subtype) K 1 at hk
      rw [Jacquet.Localization.relations_one] at hk
      exact hk
    apply (Submodule.span_le.mpr ?_) hk'
    rintro _ ⟨⟨k, y⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (ρ := σ.comp (⊤ : Subgroup K).subtype) ⟨k, Subgroup.mem_top k⟩ y
  let τ := σ.comp (⊤ : Subgroup K).subtype
  let := Compact.finite_orbit_of_smooth σ hs' ⊤ isCompact_univ x
  let I := Compact.orbit τ x
  let := Fintype.ofFinite I
  choose k hk using (fun i : I => i.property)
  refine ⟨I, inferInstance, fun i => (k i).val.val, ?_, ?_⟩
  · exact ⟨⟨x, 1, by simp⟩, hk _⟩
  · change Compact.orbitMean τ x = 0 at hz
    rw [Compact.orbitMean_eq_finiteMean] at hz
    have hc : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (Fintype.card I : ℂ)⁻¹ • (∑ i : I, i.val) = 0 at hz
    change ∑ i : I, τ (k i) x = 0
    simp only [hk]
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hc)

private theorem exists_other_nonzero {I : Type} [Fintype I] (v : I → V)
    (hv : ∑ i, v i = 0) (w : V) (hw : w ≠ 0) (hi : ∃ i, v i = w) :
    ∃ i, v i ≠ 0 ∧ v i ≠ w := by
  classical
  by_contra! h
  let s := Finset.univ.filter fun i => v i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hw⟩⟩
  have hz : (s.card : ℂ) • w = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    calc
      _ = ∑ i ∈ s, v i := Finset.sum_congr rfl fun i hi => (h i (Finset.mem_filter.mp hi).2).symm
      _ = ∑ i, v i := by
        unfold s
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hh : v i = 0 <;> simp [hh]
      _ = 0 := hv
  exact hw ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hs.card_pos.ne'))

end Finite

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

local notation "𝒱" => ValuativeRel.valuation F
private theorem h₀₁ : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
local notation "N" => kpTransvectionLift σ hn h₀₁

private theorem exists_transvection_of_radical {u : σ.Extension}
    (hu : u ∈ @ClosedSemidirect.Triple.U _ _ D.topology
      (kpParabolicTriple σ D hn (BlockShape.singletons 2))) :
    ∃ c : F, N c = u := by
  have h := kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hu
  refine ⟨(projection σ u).val 0 1, ?_⟩
  refine Eq.trans ?_ (kpUpperUnipotentLift_projection σ D hn hu h)
  unfold kpTransvectionLift
  congr 1
  apply Subtype.ext
  apply Units.ext
  ext i j
  change Matrix.transvection (0 : Fin 2) 1 _ i j = _
  have he : (projection σ u).val 1 0 = 0 := h.1 (show (0 : Fin 2) < 1 by decide)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection]
  · exact (h.2 0).symm
  · exact he.symm
  · exact (h.2 1).symm

private theorem move_transvection (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {t : σ.Extension} {d : Fin 2 → Fˣ} (ht : projection σ t = diagonalUnits d)
    {c : F} (hc : 𝒱 c ≤ 𝒱 ((d 1 : F) / (d 0 : F))) :
    ∃ k ∈ D.lift.range, t * N c = k * t := by
  let r := (d 1 : F) / (d 0 : F)
  have hr : r ≠ 0 := div_ne_zero (d 1).ne_zero (d 0).ne_zero
  have hi : c / r ∈ (𝒱).integer := by
    change 𝒱 (c / r) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ hc zero_le
  refine ⟨N (c / r), hD.kpTransvectionLift_mem h₀₁ hi, ?_⟩
  rw [← eq_inv_mul_iff_mul_eq, ← mul_assoc, inv_mul_kpTransvectionLift_mul hn h₀₁ ht]
  rw [mul_comm ((d 0 : F)⁻¹), ← div_eq_mul_inv, mul_div_cancel₀ _ hr]

set_option maxHeartbeats 800000 in
private theorem next_diagonal (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {t : σ.Extension} {d : Fin 2 → Fˣ} (ht : projection σ t = diagonalUnits d)
    (hd : 1 ≤ 𝒱 ((d 1 : F) / (d 0 : F)))
    {c : F} (hc : 𝒱 ((d 1 : F) / (d 0 : F)) < 𝒱 c) :
    ∃ (s : σ.Extension) (e : Fin 2 → Fˣ), projection σ s = diagonalUnits e ∧
      𝒱 c < 𝒱 ((e 1 : F) / (e 0 : F)) ∧
      ∃ k ∈ D.lift.range, ∃ l ∈ D.lift.range, t * N c = k * s * l := by
  have h1 := hd.trans_lt hc
  have hp := zero_lt_one.trans h1
  have hne : c ≠ 0 := fun h => by simp [h] at hp
  let a := Units.mk0 c hne
  let w := simpleReflection (0 : Fin 2) 1
  let p := permutation 2 F w
  have hK : p ∈ GeneralLinear.PositiveSpherical.maximalCompact F 1 :=
    GeneralLinear.PositiveSpherical.permutation_mem_maximalCompact w
  let g := D.lift (hD.baseElement p hK)
  have hg : projection σ g = p := D.projects _
  have hgK : g ∈ D.lift.range := ⟨_, rfl⟩
  have hsw : projection σ (g⁻¹ * t * g) = diagonalUnits (d ∘ w) := by
    rw [map_mul, map_mul, map_inv, hg, ht]
    exact permutation_inv_conj_diagonalUnits w d
  have hval : 𝒱 (c⁻¹) ≤ 𝒱 (((d ∘ w) 1 : F) / ((d ∘ w) 0 : F)) := by
    change 𝒱 (c⁻¹) ≤ 𝒱 ((d 0 : F) / (d 1 : F))
    rw [← inv_div, map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_one.trans_le hd) hc.le
  obtain ⟨k, hk, hmove⟩ := move_transvection hD hsw hval
  have hi : c⁻¹ ∈ (𝒱).integer := by
    change 𝒱 (c⁻¹) ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h1.le
  let e := (d ∘ w) * kpRankOneDiagonal 0 1 a
  refine ⟨(g⁻¹ * t * g) * kpRankOneTorus σ hn h₀₁ g c, e, ?_, ?_,
    g * k, mul_mem hgK hk, kpRankOneLower σ hn h₀₁ g c,
    mul_mem (mul_mem (inv_mem hgK) (hD.kpTransvectionLift_mem h₀₁ hi)) hgK, ?_⟩
  · erw [map_mul, hsw, projection_kpRankOneTorus hn h₀₁ hg a, ← map_mul]
  · change 𝒱 c < 𝒱 (((d 0 : F) * c) / ((d 1 : F) * -c⁻¹))
    rw [show ((d 0 : F) * c) / ((d 1 : F) * -c⁻¹) =
        -(c * (c / ((d 1 : F) / (d 0 : F)))) by rw [div_div_eq_mul_div]; field_simp,
      Valuation.map_neg, map_mul, map_div₀]
    exact lt_mul_of_one_lt_right hp ((one_lt_div₀ (zero_lt_one.trans_le hd)).mpr hc)
  · calc
      _ = g * (g⁻¹ * t * g) * (g⁻¹ * N c) := by group
      _ = _ := by
        rw [inv_mul_kpTransvectionLift_eq hn h₀₁, ← mul_assoc, ← mul_assoc,
          mul_assoc g _ (N _), hmove]
        group

/-- Injectivity on spherical vectors of the quotient by the lifted Borel radical. -/
def RankTwoSphericalJacquetInjection (σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) : Prop :=
  IsKPNormalizedIntegralSplitData σ D hn →
  letI := D.topology
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V),
    IsSmooth ρ → Set.InjOn (Jacquet.mk ρ (kpParabolicTriple σ D hn (BlockShape.singletons 2)).U)
      (fixedVectors ρ D.lift.range : Set V)

set_option maxHeartbeats 1500000 in
/-- A nonzero vector fixed by the normalized integral lift in rank two survives in
    the upper unipotent coinvariants. -/
theorem rankTwo_spherical_jacquet_ne_zero (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
    (hs : letI := D.topology; IsSmooth ρ) (x : V) (hx : x ≠ 0)
    (hfix : x ∈ fixedVectors ρ D.lift.range) :
    letI := D.topology
    Jacquet.mk ρ (kpParabolicTriple σ D hn (BlockShape.singletons 2)).U x ≠ 0 := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  intro hz
  obtain ⟨I, fI, u, hi, hsum⟩ := finite_sum_of_jacquet_zero ρ hs _
    (kpBorelRadical_isLimitOfCompactSubgroups σ D hn) x hz
  choose c hc using fun i => exists_transvection_of_radical (u i).property
  let A := Compact.averageMap ρ hs (kpLiftOpenSubgroup σ D) hD.compact_open.1
  have ha (k : σ.Extension) (hk : k ∈ D.lift.range) (v : V) : A (ρ k v) = A v :=
    Compact.orbitMean_apply (ρ.comp D.lift.range.subtype) ⟨k, hk⟩ v
  let S := Finset.univ.filter fun i : I => ∃ (t : σ.Extension) (d : Fin 2 → Fˣ),
    projection σ t = diagonalUnits d ∧ 1 ≤ 𝒱 ((d 1 : F) / (d 0 : F)) ∧
    𝒱 ((d 1 : F) / (d 0 : F)) < 𝒱 (c i) ∧ A (ρ (t * N (c i)) x) ≠ 0
  have step (t : σ.Extension) (d : Fin 2 → Fˣ) (ht : projection σ t = diagonalUnits d)
      (hd : 1 ≤ 𝒱 ((d 1 : F) / (d 0 : F))) (ha' : A (ρ t x) ≠ 0) :
      ∃ i ∈ S, 𝒱 ((d 1 : F) / (d 0 : F)) < 𝒱 (c i) := by
    have hzero := congrArg (A.comp (ρ t)) hsum
    simp only [map_sum, map_zero, LinearMap.comp_apply] at hzero
    obtain ⟨i, hne, hdiff⟩ := exists_other_nonzero _ hzero _ ha'
      (hi.imp fun _ he => by rw [he])
    have he : A (ρ (t * N (c i)) x) = A (ρ t (ρ (u i) x)) := by
      rw [hc, map_mul, Module.End.mul_apply]
    have hlt : 𝒱 ((d 1 : F) / (d 0 : F)) < 𝒱 (c i) := by
      by_contra! hle
      obtain ⟨k, hk, hmove⟩ := move_transvection hD ht hle
      apply hdiff
      rw [← he, hmove, map_mul, Module.End.mul_apply, ha k hk]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, d, ht, hd, hlt, he ▸ hne⟩, hlt⟩
  have hS : S.Nonempty := by
    obtain ⟨i, hi, -⟩ := step 1 1 (by simp) (by simp) (by
      rw [map_one, Module.End.one_apply, show A x = x from Compact.averageMap_id _ _ _ _ _ hfix]
      exact hx)
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hm⟩ := S.exists_max_image (fun i => 𝒱 (c i)) hS
  obtain ⟨t, d, ht, hd, hlt, hne⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨s, e, hs', hgt, k, hk, l, hl, he⟩ := next_diagonal hD ht hd hlt
  have hfix' : ρ l x = x := hfix ⟨l, hl⟩
  rw [he, map_mul, Module.End.mul_apply, hfix', map_mul, Module.End.mul_apply, ha k hk] at hne
  obtain ⟨j, hj, hj'⟩ := step s e hs' (hd.trans (hlt.trans hgt).le) hne
  exact (hm j hj).not_gt (hgt.trans hj')

theorem rankTwo_spherical_jacquet_injection :
    RankTwoSphericalJacquetInjection σ D hn := by
  let := D.topology
  intro hD V _ _ ρ hs x hx y hy he
  by_contra h
  apply rankTwo_spherical_jacquet_ne_zero hD ρ hs _ (sub_ne_zero.mpr h)
    ((fixedVectors ρ D.lift.range).sub_mem hx hy)
  exact (map_sub _ x y).trans (sub_eq_zero.mpr he)

end Langlands.KazhdanPatterson
