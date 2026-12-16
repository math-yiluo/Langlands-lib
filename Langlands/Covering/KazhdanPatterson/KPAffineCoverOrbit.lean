import Langlands.Covering.KazhdanPatterson.KPAffineCoverTest
import Langlands.Covering.KazhdanPatterson.KPAffineSplitting
import Langlands.Covering.KazhdanPatterson.KPTraceSingularPower
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePseudoTests
import Langlands.BaseChange.CuspFormOrbitalVanishing

/-! # Orbital integrals of a single affine generic character on a tame cover -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear LevelZero ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange TraceFormula QuotientIntegration CharZeroLocalField Filter
open NormalizedTwoCocycle.Extension (projection sectionMap inl projection_inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open private tame_limit coprime_of_residue from Langlands.Covering.KazhdanPatterson.KPAffineTamePower
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ} {A : Type*} [CommGroup A]
  {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
  {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)}
  {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ}
local notation "G" => GeneralLinear (m+1) F

namespace kpAffinePullback
open private exists_translate translate from Langlands.Covering.KazhdanPatterson.KPAffineCoverTest

omit [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] in
private theorem conj_mem (hn : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y)
    {x : σ.Extension} (hx : x ∈ S) (a : σ.Extension)
    (ha : projection σ (a * x * a⁻¹) ∈ iwahoriRadical m) : a * x * a⁻¹ ∈ S := by
  obtain ⟨y, hy, rfl⟩ := (hs' x).mp hx
  refine (hs' _).mpr ⟨a * y * a⁻¹, ?_, conj_pow⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  obtain ⟨k, _, hk⟩ := tame_limit hn' (residueChar_prime F).pos (coprime_of_residue hn)
    (kpAffine_tendsto hy)
  simp only [map_mul, map_inv, map_pow] at ha ⊢
  have ht := (hk.const_mul (projection σ a)).mul_const (projection σ a)⁻¹
  apply isCompact_iwahoriRadical.isClosed.mem_of_tendsto ht
  filter_upwards with i
  have hm := inv_mem (pow_mem ha (k i))
  rw [conj_pow, conj_inv] at hm
  exact hm

/-- Along each conjugacy orbit the splitting either misses the orbit or contains
all of it above the Iwahori radical. -/
theorem orbit_eq (hn : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y)
    {f : SchwartzBruhat G} (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0) (δ : σ.Extension) :
    ∃ b : ℂ, ∀ a : σ.Extension, kpAffinePullback S ho hc hp f (a⁻¹ * δ * a) =
      b * f ((projection σ a)⁻¹ * projection σ δ * projection σ a) := by
  by_cases h : ∃ z : σ.Extension, z⁻¹ * δ * z ∈ S
  · obtain ⟨z, hz⟩ := h
    refine ⟨1, fun a => ?_⟩
    rw [one_mul, ← map_inv, ← map_mul, ← map_mul]
    by_cases ha : a⁻¹ * δ * a ∈ S
    · exact of_mem ha _
    rw [of_notMem ha]
    refine (hf _ fun ht => ha ?_).symm
    have he : a⁻¹ * z * (z⁻¹ * δ * z) * (a⁻¹ * z)⁻¹ = a⁻¹ * δ * a := by group
    exact he ▸ conj_mem hn hs' hz (a⁻¹ * z) (by rw [he]; exact ht)
  · refine ⟨0, fun a => ?_⟩
    rw [zero_mul, of_notMem (fun ha => h ⟨a, ha⟩)]

theorem orbit_sum [Fintype A] (hn : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y)
    {f : SchwartzBruhat G} (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0)
    (δ : σ.Extension) (e : A → ℂ) :
    ∃ b : ℂ, ∀ a : σ.Extension,
      (∑ c, kpAffinePullback S ho hc hp f (inl σ c * (a⁻¹ * δ * a)) * e c) =
        b * f ((projection σ a)⁻¹ * projection σ δ * projection σ a) := by
  choose b hb using fun c => orbit_eq (ho := ho) (hc := hc) (hp := hp) hn hs' hf (inl σ c * δ)
  refine ⟨∑ c, b c * e c, fun a => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : inl σ c * (a⁻¹ * δ * a) = a⁻¹ * (inl σ c * δ) * a := by
    rw [← mul_assoc, ← mul_assoc, ← (Subgroup.mem_center_iff.mp (σ.inl_mem_center c) a⁻¹), mul_assoc a⁻¹]
  rw [he, hb, map_mul, projection_inl, one_mul, mul_right_comm]

theorem vanishing_of_linear (hn : (n : Residue F) ≠ 0)
    (hs' : ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y)
    {f : SchwartzBruhat G} (hf : ∀ x, x ∉ iwahoriRadical m → f x = 0)
    (hv : HasVanishingNonEllipticOrbitalIntegrals f) :
    HasVanishingNonEllipticCoverOrbitalIntegrals σ (kpAffinePullback S ho hc hp f) := by
  intro δ hx hne _ ν hreg hinv
  obtain ⟨b, hb⟩ := orbit_eq (ho := ho) (hc := hc) (hp := hp) hn hs' hf δ
  have hv' := hv _ hx hne ν hreg hinv
  rw [orbital_out] at hv'
  rw [coverOrbitalIntegral]
  simp_rw [hb, NormalizedTwoCocycle.Extension.projection_sectionMap]
  rw [integral_const_mul, hv', mul_zero]

set_option maxHeartbeats 600000 in
theorem single_cusp [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    {r : Fin (m+1) → Residue F} (hr : ∀ i, r i ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (hn : (n : Residue F) ≠ 0)
    (hs : S.map (projection σ) = iwahoriRadical m) :
    IsCoverSupercuspForm σ (kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r)) := by
  intro B hB N hN _ μ hμ x y
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (DFunLike.ext _ _ fun s => by rw [h s, AddChar.one_apply])
  obtain ⟨z, hz, he⟩ := exists_translate hϖ hA hn hs B hB N hN x r hr t
  let f (u : N) := kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) (x * u.val * y)
  have hf : (fun u => f (z * u)) = fun u => ψ t * f u := by
    funext u
    have hu : x * (z * u : N).val * y = (x * z.val * x⁻¹) * (x * u.val * y) := by
      simp only [Subgroup.coe_mul]; group
    dsimp only [f]
    rw [hu, translate hϖ hs hz, he]
  have hh := integral_mul_left_eq_self (μ := μ) f z
  rw [hf, integral_const_mul] at hh
  exact Classical.byContradiction fun h => ht ((mul_eq_right₀ h).mp hh)

end kpAffinePullback

theorem kpAffineGeneric_vanishing [CharZero F]
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    {r : Fin (m+1) → Residue F} (hr : ∀ i, r i ≠ 0) :
    HasVanishingNonEllipticOrbitalIntegrals (affineGenericTest ϖ ψ r) := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  apply hasVanishingNonEllipticOrbitalIntegrals_of_compatible Measure.haar
  exact cuspFormOrbitalVanishing F (m+1) (Nat.succ_pos m) Measure.haar (affineGenericTest ϖ ψ r)
    (hasVanishingConstantTerms_testFunction ψ r hϖ hψ hr)

/-- A single affine generic character gives a supercusp test on the tame splitting
with vanishing nonelliptic orbital integrals. -/
def KPAffineCoverOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} {A : Type*} [CommGroup A]
    {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
    {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)}
    {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {r : Fin (m+1) → Residue F},
    Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → (∀ i, r i ≠ 0) →
    (∀ a : A, a ^ n = 1) → (n : Residue F) ≠ 0 → S.map (projection σ) = iwahoriRadical m →
    (∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y) →
    let f := kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r)
    IsCoverSupercuspForm σ f ∧ HasVanishingNonEllipticCoverOrbitalIntegrals σ f

theorem kpAffineCoverOrbit : KPAffineCoverOrbitStatement := by
  intro F _ _ _ _ _ m n A _ σ _ _ _ _ S ho hc hp ϖ ψ r hϖ hψ hr hA hn hs hs'
  exact ⟨kpAffinePullback.single_cusp hϖ hψ hr hA hn hs,
    kpAffinePullback.vanishing_of_linear hn hs' (fun _ => testFunction_of_not_mem ϖ ψ r)
      (kpAffineGeneric_vanishing hϖ hψ hr)⟩

end Langlands.KazhdanPatterson
