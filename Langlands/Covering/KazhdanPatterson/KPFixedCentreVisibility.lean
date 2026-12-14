import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestRows
import Langlands.BaseChange.LeviQuotientIwasawa
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.OrbitSpan

/-! # Representations detected by the first ordinary auxiliary test -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange GeneralLinear BaseChange.TwistedVanDijk
open scoped Classical

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_locallyCompact unipotentSubgroup_secondCountable integralGL_secondCountable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "G" => GeneralLinear r F

section Iwasawa
attribute [local instance] glMeasurableSpace glBorelSpace
variable (B : BlockShape r)
local notation "M" => B.Levi F
local notation "U" => B.unipotentSubgroup F
local notation "K" => TwistedVanDijk.integralGL F r

set_option maxHeartbeats 1500000 in
private theorem integral_zero_of_radical (μ : Measure G) [μ.IsHaarMeasure] (w : G → ℂ)
    (hw : ∀ m : M, ∀ k : K, ∫ u : U, w (B.leviEmbedding F m * u.val * k.val)
      ∂orbitalDescentRadicalHaar B = 0) : ∫ x, w x ∂μ = 0 := by
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F r
  let s (x : (M × U) × K) : G := (parabolicProduct B x.1).val * x.2.val
  have hs : Measurable s :=
    ((continuous_subtype_val.comp ((continuous_parabolicProduct B).comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hmap : glHaar F r = ((μM.prod μU).prod μK).map s :=
    iwasawa_measure_eq B _ _ _ _ (glHaar_integralGL F r)
      (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B)
  rw [Measure.isMulLeftInvariant_eq_smul μ (glHaar F r), integral_smul_nnreal_measure]
  suffices (∫ x, w x ∂glHaar F r) = 0 by rw [this, smul_zero]
  rw [hmap]
  by_cases hi : Integrable w (((μM.prod μU).prod μK).map s)
  · have hc := hi.comp_measurable hs
    rw [integral_map hs.aemeasurable hi.aestronglyMeasurable]
    change (∫ x, (w ∘ s) x ∂(μM.prod μU).prod μK) = 0
    rw [integral_prod_symm _ hc]
    apply integral_eq_zero_of_ae
    filter_upwards [hc.prod_left_ae] with k hk
    rw [integral_prod _ hk]
    exact integral_eq_zero_of_ae (ae_of_all _ fun m => hw m k)
  · exact integral_undef hi

end Iwasawa

variable [mG : MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]
    {π : Representation ℂ (GeneralLinear r F) V} {f : SchwartzBruhat (GeneralLinear r F)}

set_option maxHeartbeats 1500000 in
/-- The image of a supercusp test projects to zero in each proper Jacquet quotient. -/
theorem IsGLSupercuspForm.jacquet_zero (hf : IsGLSupercuspForm f) (hπ : IsSmooth π)
    (B : BlockShape r) (hB : 1 < B.length) (v : V) :
    Jacquet.mk π (B.unipotentSubgroup F) (Hecke.integratedAction μ π hπ f v) = 0 := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  let : MeasurableSpace G := glMeasurableSpace F r
  let : BorelSpace G := glBorelSpace F r
  let N := B.unipotentSubgroup F
  let q := Jacquet.mk π N
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  change (L.comp q) _ = 0
  rw [Hecke.integratedAction_dual]
  apply integral_zero_of_radical B
  intro m k
  let a := B.leviEmbedding F m
  have hconst (u : N) : (L.comp q) (π (a * u.val * k.val) v) =
      (L.comp q) (π (a * k.val) v) := by
    have hu : a * u.val * a⁻¹ ∈ N := by
      simpa only [map_inv, inv_inv, a] using leviEmbedding_conj_mem_unipotentSubgroup B m⁻¹ u.property
    have he : a * u.val * k.val = (a * u.val * a⁻¹) * (a * k.val) := by group
    rw [he, map_mul, Module.End.mul_apply]
    exact congrArg L (Jacquet.mk_apply_subgroup π N ⟨_, hu⟩ _)
  change (∫ u : N, f (a * u.val * k.val) * (L.comp q) (π (a * u.val * k.val) v)
    ∂orbitalDescentRadicalHaar B) = 0
  simp_rw [hconst]
  rw [integral_mul_const, hf B hB _ (orbitalDescentRadicalHaar_isHaarMeasure B) a k.val, zero_mul]

/-- Nonzero action of a supercusp test on an irreducible admissible
representation forces supercuspidality. -/
theorem IsGLSupercuspForm.supercuspidal_of_action (hf : IsGLSupercuspForm f)
    (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (hne : Hecke.integratedAction μ π ha.1 f ≠ 0) : IsSupercuspidal π := by
  obtain ⟨v, hv⟩ : ∃ v, Hecke.integratedAction μ π ha.1 f v ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  refine (isSupercuspidal_iff_standard π).2 ⟨ha, ?_⟩
  intro B hp
  have hB : 1 < B.length := by
    by_contra hn
    apply hp
    refine eq_top_iff.mpr fun g _ => (B.mem_parabolic_iff F g).mpr fun i j _ _ hji => ?_
    have : j.val < i.val := hji
    omega
  let q := Jacquet.mk π (B.unipotentSubgroup F)
  have he : (⊤ : Submodule ℂ V) ≤ LinearMap.ker q := by
    rw [← span_range_orbit_eq_top hi hv, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change q (π a (Hecke.integratedAction μ π ha.1 f v)) = 0
    rw [← Hecke.integratedAction_leftTranslate]
    have ht : IsGLSupercuspForm (Hecke.TestFunction.leftTranslate a f) := by
      intro D hD ν hν x y
      simp only [Hecke.TestFunction.leftTranslate_apply, ← mul_assoc]
      exact hf D hD ν hν (a⁻¹ * x) y
    exact ht.jacquet_zero μ ha.1 B hB v
  constructor
  intro x y
  obtain ⟨w, rfl⟩ := Jacquet.mk_surjective π (B.unipotentSubgroup F) x
  obtain ⟨z, rfl⟩ := Jacquet.mk_surjective π (B.unipotentSubgroup F) y
  exact (show q w = 0 from he Submodule.mem_top).trans
    (show q z = 0 from he Submodule.mem_top).symm

/-- The irreducible admissible representations with nonzero trace against
some supercusp test are necessarily supercuspidal. -/
theorem IsGLSupercuspForm.supercuspidal_of_trace (hf : IsGLSupercuspForm f)
    (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (hne : Character.distribution μ π ha f ≠ 0) : IsSupercuspidal π := by
  apply hf.supercuspidal_of_action μ ha hi
  intro h
  have hz : Character.finiteRankIntegratedAction μ π ha f = 0 := Subtype.ext h
  exact hne (by rw [Character.distribution_apply, hz, map_zero])

/-- The selected representation can be isolated on the entire ordinary family
by a test meeting the first auxiliary place conditions. -/
def HasKPFirstTraceRow {I : Type} {W : I → Type} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ G (W i)) (ha : ∀ i, IsAdmissible (ρ i)) (t : I) : Prop :=
  ∃ g, RealizesKPTraceRow μ ρ ha t Set.univ True False g

/-- With a common central character, the possible first-place rows are
exactly those indexed by supercuspidal members. -/
theorem hasKPFirstTraceRow_iff [CharZero F] (hr : 0 < r)
    {I : Type} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (ha : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible) {χ : Subgroup.center G →* ℂˣ}
    (hz : ∀ i, HasCentralCharacterRep (ρ i) χ) (t : I) :
    HasKPFirstTraceRow μ ρ ha t ↔ IsSupercuspidal (ρ t) := by
  refine ⟨?_, exists_kpSupercuspTraceRow hr μ ρ ha hi hz t⟩
  rintro ⟨g, _, h, _, he⟩
  apply (h trivial).supercuspidal_of_trace μ (ha t) (hi t)
  rw [he t (Set.mem_univ _), ite_eq_left ⟨Representation.Equiv.refl _⟩]
  exact one_ne_zero

end Langlands.KazhdanPatterson
