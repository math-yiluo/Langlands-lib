import Langlands.Representation.Hecke.LevelHeckeSampleIntegral
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.PGroup

/-! # Index control from contraction by powers -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Filter Topology TopologicalSpace MeasureTheory Measure

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- On an identity neighborhood, the iterates of one positive power map
converge pointwise to the identity element. -/
def HasPowerContraction (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
    ∀ x ∈ U, Tendsto (fun n : ℕ => x ^ r ^ n) atTop (𝓝 1)

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (K : CompactOpenLevel G)

private theorem small_normal (U : Set G) (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ H : OpenNormalSubgroup K.subgroup, ∀ h : K.subgroup, h ∈ H → (h : G) ∈ U := by
  have : CompactSpace K.subgroup := isCompact_iff_compactSpace.mp K.isCompact
  exact ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_subtype_val (p := fun g => g ∈ K.subgroup))) hu

theorem normalLevels_shrink : ShrinksToOne (atBot : Filter (OpenNormalSubgroup K.subgroup))
    (fun N => N.toSubgroup) := by
  intro U ho hu
  obtain ⟨H, hH⟩ := small_normal K U ho hu
  filter_upwards [eventually_le_atBot H] with N hN
  exact fun j => hH _ (hN j.property)

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem finite_quotient (N : OpenNormalSubgroup K.subgroup) :
    Finite (K.subgroup ⧸ N.toSubgroup) := by
  have : CompactSpace K.subgroup := isCompact_iff_compactSpace.mp K.isCompact
  exact Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen

/-- Every finite quotient by an open normal subgroup of the compact level has
order dividing some power of a fixed positive integer. -/
theorem HasPowerContraction.quotient_order (hG : HasPowerContraction G) :
    ∃ B : ℕ, 0 < B ∧ ∀ N : OpenNormalSubgroup K.subgroup,
      ∃ e : ℕ, Nat.card (K.subgroup ⧸ N.toSubgroup) ∣ B ^ e := by
  obtain ⟨r, hr, U, ho, hu, ht⟩ := hG
  obtain ⟨H, hH⟩ := small_normal K U ho hu
  have := finite_quotient K H
  let m := Nat.card (K.subgroup ⧸ H.toSubgroup)
  refine ⟨m * r, Nat.mul_pos Nat.card_pos hr, fun N => ?_⟩
  have := finite_quotient K N
  apply isPGroup_iff_card_dvd_pow.mp
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ^ m ∈ H.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  have ht' : Tendsto (fun i : ℕ => (g ^ m) ^ r ^ i) atTop (𝓝 (1 : K.subgroup)) := by
    rw [tendsto_subtype_rng]
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using ht _ (hH _ hg)
  obtain ⟨i, hi⟩ := (ht'.eventually (N.toOpenSubgroup.isOpen.mem_nhds N.one_mem)).exists
  have he : (↑g : K.subgroup ⧸ N.toSubgroup) ^ (m * r ^ i) = 1 := by
    rw [← QuotientGroup.mk_pow, pow_mul, QuotientGroup.eq_one_iff]
    exact hi
  refine ⟨i+1, orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr he).trans ?_)⟩
  rw [mul_pow]
  exact Nat.mul_dvd_mul (dvd_pow_self m (Nat.succ_ne_zero i)) (pow_dvd_pow r (Nat.le_succ i))

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Contraction passes through a continuous open homomorphism on a subgroup. -/
theorem HasPowerContraction.of_open_map (h : HasPowerContraction G) {H : Type*}
    [Group H] [TopologicalSpace H] (S : Subgroup G) (f : S →* H) (hc : Continuous f)
    (ho : IsOpenMap f) : HasPowerContraction H := by
  obtain ⟨r, hr, U, hu, h1, ht⟩ := h
  refine ⟨r, hr, f '' (S.subtype ⁻¹' U), ho _ (hu.preimage continuous_subtype_val),
    ⟨1, h1, map_one _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have he : Tendsto (fun n : ℕ => x ^ r ^ n) atTop (𝓝 (1 : S)) := by
    rw [tendsto_subtype_rng]
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using ht x hx
  simpa only [Function.comp_def, map_pow, map_one] using (hc.tendsto 1).comp he

section

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {L : CompactOpenLevel E} {d : ℕ}

theorem MatrixSeparation.integral_eq_zero_of_contraction (h : MatrixSeparation L d)
    (hE : HasPowerContraction E) (a : LevelHeckeAlgebra ℂ L.subgroup)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ L.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ a).trace = 0)
    {T : E → ℤ} (hT : IsLocallyConstant T) (hlift : HasClassPowerLifts T) :
    (∫ g, Hecke.LevelCorner.toCorner μ L.openSubgroup L.isCompact a g * (T g : ℂ) ∂μ) = 0 := by
  classical
  have : Nonempty (OpenNormalSubgroup L.subgroup) := by
    obtain ⟨H, _⟩ := small_normal L Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨H⟩
  let D (N : OpenNormalSubgroup L.subgroup) := N.toSubgroup
  have : ∀ i, (D i).Normal := fun i => i.isNormal'
  let _ : ∀ i, Fintype (L.subgroup ⧸ D i) := fun i => @Fintype.ofFinite _ (finite_quotient L i)
  refine h.integral_eq_zero μ (D := D) (normalLevels_shrink L) ?_ a ht hT hlift
  obtain ⟨B, hB, horder⟩ := hE.quotient_order L
  refine ⟨B, fun p hp hprime => Eventually.of_forall fun i hd => ?_⟩
  obtain ⟨e, he⟩ := horder i
  have hd' : p ∣ Nat.card (L.subgroup ⧸ D i) := by rwa [Nat.card_eq_fintype_card]
  exact hp.not_ge (Nat.le_of_dvd hB (hprime.dvd_of_dvd_pow (hd'.trans he)))

end

end Langlands.Shimura.LevelHecke
