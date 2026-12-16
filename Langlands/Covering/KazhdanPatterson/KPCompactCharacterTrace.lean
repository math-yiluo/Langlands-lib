import Langlands.Representation.Character.Basic
import Langlands.Representation.Hecke.IntegratedConvolution
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Traces of compact subgroup characters and scalar commutators -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis Hecke

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The space transforming under `H` by the inverse of the test character. -/
def kpTestEigenspace (ρ : Representation ℂ G V) (H : Subgroup G) (f : G → ℂ) : Submodule ℂ V where
  carrier := {v | ∀ g ∈ H, f g • ρ g v = v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw g hg
    rw [map_add, smul_add, hv g hg, hw g hg]
  smul_mem' := by
    intro a v hv g hg
    rw [map_smul, smul_comm, hv g hg]

variable {ρ : Representation ℂ G V} {H : Subgroup G} {f : G → ℂ}

/-- A normalizer preserving the character acts on the corresponding eigenspace. -/
theorem kpTestEigenspace.map_mem (a : G)
    (ha : ∀ g ∈ H, a⁻¹ * g * a ∈ H ∧ f (a⁻¹ * g * a) = f g)
    {v : V} (hv : v ∈ kpTestEigenspace ρ H f) : ρ a v ∈ kpTestEigenspace ρ H f := by
  intro g hg
  obtain ⟨h,he⟩ := ha g hg
  calc
    _ = ρ a (f (a⁻¹ * g * a) • ρ (a⁻¹ * g * a) v) := by
      rw [map_smul, he, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
        ← map_mul, mul_assoc a⁻¹, mul_inv_cancel_left]
    _ = ρ a v := by rw [hv _ h]

private theorem det_restrict_ne_zero (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (ρ : Representation ℂ G V) (a : G) (ha : ∀ v ∈ S, ρ a v ∈ S) :
    LinearMap.det ((ρ a).restrict ha) ≠ 0 := by
  have hi : Function.Injective ((ρ a).restrict ha) := by
    intro x y h
    have he : ρ a x.val = ρ a y.val := congrArg Subtype.val h
    apply Subtype.ext
    simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      using congrArg (ρ a⁻¹) he
  exact (LinearEquiv.ofInjectiveEndo _ hi).isUnit_det'.ne_zero

/-- The order of a scalar commutator divides the dimension of a common stable space. -/
theorem kp_dvd_finrank_of_scalar_commutator (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (ρ : Representation ℂ G V) (a b : G) (ha : ∀ v ∈ S, ρ a v ∈ S)
    (hb : ∀ v ∈ S, ρ b v ∈ S) {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hab : ∀ v : V, ρ a (ρ b v) = z • ρ b (ρ a v)) : d ∣ Module.finrank ℂ S := by
  let A := (ρ a).restrict ha
  let B := (ρ b).restrict hb
  have he : A * B = z • (B * A) := by
    ext v
    exact hab v.val
  have hd := congrArg LinearMap.det he
  rw [map_mul, LinearMap.det_smul, map_mul, mul_comm (LinearMap.det A)] at hd
  apply (hz.pow_eq_one_iff_dvd _).mp
  exact mul_right_cancel₀ (mul_ne_zero (det_restrict_ne_zero S ρ b hb)
    (det_restrict_ne_zero S ρ a ha)) (hd.symm.trans (one_mul _).symm)

section Test
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A character on an open subgroup, extended by zero. -/
def IsKPCharacterTest (H : Subgroup G) (f : SchwartzBruhat G) : Prop :=
  f 1 = 1 ∧ (∀ x ∉ H, f x = 0) ∧ ∀ g ∈ H, ∀ x, f (g * x) = f g * f x

variable [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {φ : SchwartzBruhat G}

theorem IsKPCharacterTest.range_le (hf : IsKPCharacterTest H φ) (hρ : IsSmooth ρ) :
    (integratedAction μ ρ hρ φ).range ≤ kpTestEigenspace ρ H φ := by
  rintro _ ⟨v,rfl⟩ g hg
  have he : φ g • TestFunction.leftTranslate g φ = φ := by
    ext x
    change φ g * TestFunction.leftTranslate g φ x = φ x
    rw [TestFunction.leftTranslate_apply, ← hf.2.2 g hg, mul_inv_cancel_left]
  rw [← integratedAction_leftTranslate, ← LinearMap.smul_apply, ← map_smul, he]

theorem IsKPCharacterTest.action (hf : IsKPCharacterTest H φ) (hH : IsOpen (H : Set G))
    (hρ : IsSmooth ρ) {v : V} (hv : v ∈ kpTestEigenspace ρ H φ) :
    integratedAction μ ρ hρ φ v = (μ.real (H : Set G) : ℂ) • v := by
  have he : actionIntegrand ρ hρ φ v = (SimpleFunc.const G v).restrict (H : Set G) := by
    ext x
    rw [SimpleFunc.restrict_apply _ hH.measurableSet, actionIntegrand_apply]
    by_cases hx : x ∈ H
    · simp only [SimpleFunc.const_apply, Set.indicator_of_mem hx, hv x hx]
    · simp [hx, hf.2.1 x hx]
  rw [integratedAction_apply, he]
  exact AlgebraicIntegral.integral_indicator_const _ hH.measurableSet v

/-- Trace on a compact open character test, with a divisibility criterion for its
multiplicity given by two elements preserving the test character. -/
def KPCompactCharacterTraceStatement : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure] (H : Subgroup G),
    IsOpen (H : Set G) → IsCompact (H : Set G) →
    ∀ (φ : SchwartzBruhat G), IsKPCharacterTest H φ →
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ha : IsAdmissible ρ),
      let S := kpTestEigenspace ρ H φ
      FiniteDimensional ℂ S ∧
      Character.distribution μ ρ ha φ = (μ.real (H : Set G) : ℂ) * (Module.finrank ℂ S : ℂ) ∧
      ∀ (a b : G), (∀ g ∈ H, a⁻¹ * g * a ∈ H ∧ φ (a⁻¹ * g * a) = φ g) →
        (∀ g ∈ H, b⁻¹ * g * b ∈ H ∧ φ (b⁻¹ * g * b) = φ g) →
        ∀ (d : ℕ) (z : ℂ), IsPrimitiveRoot z d → (∀ v : V, ρ a (ρ b v) = z • ρ b (ρ a v)) →
          d ∣ Module.finrank ℂ S

theorem kpCompactCharacterTrace : KPCompactCharacterTraceStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ H hH hc φ hf V _ _ ρ ha S
  let c : ℂ := μ.real (H : Set G)
  have hc' : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨hH.measure_ne_zero μ ⟨1,H.one_mem⟩, hc.measure_lt_top.ne⟩)
  let T := integratedAction μ ρ ha.1 φ
  have ht : T.range ≤ S := hf.range_le μ ha.1
  have hs : S ≤ T.range := by
    intro v hv
    refine ⟨c⁻¹ • v, ?_⟩
    rw [map_smul, show T v = c • v from hf.action μ hH ha.1 hv, inv_smul_smul₀ hc']
  have : FiniteDimensional ℂ T.range := integratedAction_finiteDimensional_range μ ρ ha φ
  have hfin : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hs
  refine ⟨hfin, ?_, ?_⟩
  · have he : FiniteRankEnd.onSubspace T S ht = c • (1 : Module.End ℂ S) := by
      ext v
      exact hf.action μ hH ha.1 v.property
    rw [Character.distribution_eq_subspace μ ρ ha φ S ht, he, map_smul, LinearMap.trace_one]
    rfl
  · intro a b h₁ h₂ d z hz hab
    exact kp_dvd_finrank_of_scalar_commutator S ρ a b
      (fun _ hv => kpTestEigenspace.map_mem a h₁ hv) (fun _ hv => kpTestEigenspace.map_mem b h₂ hv) hz hab

end Test
end Langlands.KazhdanPatterson
