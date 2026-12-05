import Langlands.BaseChange.KappaLift
import Langlands.Representation.Character.TransportProof
import Langlands.Representation.CompactCoefficient.AdmissibleLifting
import Langlands.Representation.LevelZero.Existence
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-!
# The transposed `κ`-intertwiner and its twisted character

For a smooth representation `π` of `GL_n(F)` and a `κ`-intertwiner `A` of `π`, the transpose
`ℓ ↦ ℓ ∘ A` preserves the smooth dual and is a `κ`-intertwiner of the smooth contragredient
`π̌`; its twisted character is that of `(π, A)` composed with `f ↦ f(·⁻¹)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe u uV

section Transpose

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {κ : Fˣ →* Circle} {π : Representation ℂ (GeneralLinear n F) V} {A : Module.End ℂ V}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem IsKappaIntertwiner.apply_comm (hA : IsKappaIntertwiner κ π A)
    (g : GeneralLinear n F) (v : V) :
    π g (A v) = (κ (GeneralLinear.determinant g) : ℂ) • A (π g v) :=
  congrArg (fun T : Module.End ℂ V => T v) (hA.2 g)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A `κ`-intertwiner of a smooth representation forces `κ ∘ det` to be trivial on an open
subgroup. -/
theorem IsKappaIntertwiner.exists_openSubgroup (hπ : IsSmooth π)
    (hA : IsKappaIntertwiner κ π A) :
    ∃ K : OpenSubgroup (GeneralLinear n F), ∀ k ∈ K,
      (κ (GeneralLinear.determinant k) : ℂ) = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra h
    push Not at h
    exact hA.1 (LinearMap.ext h)
  obtain ⟨K₁, hK₁⟩ := hπ v
  obtain ⟨K₂, hK₂⟩ := hπ (A v)
  refine ⟨K₁ ⊓ K₂, fun k hk => ?_⟩
  have h1 : π k v = v := (Representation.mem_invariants _ _).mp hK₁ ⟨k, hk.1⟩
  have h2 : π k (A v) = A v := (Representation.mem_invariants _ _).mp hK₂ ⟨k, hk.2⟩
  have h3 := hA.apply_comm k v
  rw [h1, h2] at h3
  have h4 : ((κ (GeneralLinear.determinant k) : ℂ) - 1) • A v = 0 := by
    rw [sub_smul, ← h3, one_smul, sub_self]
  rcases smul_eq_zero.mp h4 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hv

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The transpose of a `κ`-intertwiner maps smooth functionals to smooth functionals. -/
theorem IsKappaIntertwiner.dualMap_mem_smoothVectors (hπ : IsSmooth π)
    (hA : IsKappaIntertwiner κ π A) (ℓ : SmoothDual π) :
    A.dualMap ℓ.val ∈ smoothVectors π.dual := by
  obtain ⟨K₀, hK₀⟩ := hA.exists_openSubgroup hπ
  obtain ⟨K, hK⟩ := ℓ.property
  refine ⟨K ⊓ K₀, (Representation.mem_invariants _ _).mpr fun k => ?_⟩
  have hk := (Representation.mem_invariants _ _).mp hK ⟨k, k.2.1⟩
  have hκk : (κ (GeneralLinear.determinant ((k : GeneralLinear n F)⁻¹)) : ℂ) = 1 :=
    hK₀ _ (K₀.inv_mem k.2.2)
  apply LinearMap.ext
  intro v
  change ℓ.val (A (π ((k : GeneralLinear n F)⁻¹) v)) = ℓ.val (A v)
  have hc := hA.apply_comm ((k : GeneralLinear n F)⁻¹) v
  rw [hκk, one_smul] at hc
  rw [← hc]
  exact congrArg (fun φ : Module.Dual ℂ V => φ (A v)) hk

/-- The transpose `ℓ ↦ ℓ ∘ A` of a `κ`-intertwiner `A`, on the smooth dual. -/
def kappaTranspose (hπ : IsSmooth π) (hA : IsKappaIntertwiner κ π A) :
    Module.End ℂ (SmoothDual π) :=
  (A.dualMap.comp (smoothVectors π.dual).subtype).codRestrict (smoothVectors π.dual)
    (hA.dualMap_mem_smoothVectors hπ)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kappaTranspose_apply (hπ : IsSmooth π) (hA : IsKappaIntertwiner κ π A)
    (ℓ : SmoothDual π) (v : V) :
    (kappaTranspose hπ hA ℓ).val v = ℓ.val (A v) := rfl

/-- The transpose of a `κ`-intertwiner of a smooth representation is a `κ`-intertwiner of the
smooth contragredient. -/
theorem IsKappaIntertwiner.kappaTranspose (hπ : IsSmooth π) (hA : IsKappaIntertwiner κ π A) :
    IsKappaIntertwiner κ (smoothContragredient π) (kappaTranspose hπ hA) := by
  constructor
  · obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra h
      push Not at h
      exact hA.1 (LinearMap.ext h)
    obtain ⟨ℓ, hℓ, hℓv⟩ := CompactSplitting.exists_smooth_functional_ne_zero
      (LevelZero.compactOpen_cofinal n) π hπ hv
    intro h
    apply hℓv
    have := congrArg (fun T : Module.End ℂ (SmoothDual π) => (T ⟨ℓ, hℓ⟩).val v) h
    simpa using this
  · intro g
    apply LinearMap.ext
    intro ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ℓ.val (A (π g⁻¹ v)) =
      (κ (GeneralLinear.determinant g) : ℂ) * ℓ.val (π g⁻¹ (A v))
    rw [hA.apply_comm g⁻¹ v, map_smul, smul_eq_mul, ← mul_assoc]
    have : (κ (GeneralLinear.determinant g) : ℂ) * (κ (GeneralLinear.determinant g⁻¹) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        Circle.coe_one]
    rw [this, one_mul]

end Transpose

section Trace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {κ : Fˣ →* Circle} {π : Representation ℂ (GeneralLinear n F) V} {A : Module.End ℂ V}

/-- The twisted character of `(π̌, ℓ ↦ ℓ ∘ A)` at `φ` is that of `(π, A)` at `φ(·⁻¹)`. -/
theorem twistedDistribution_kappaTranspose (μ : Measure (GeneralLinear n F))
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (hπa : IsAdmissible π) (hdual : IsAdmissible (smoothContragredient π))
    (hA : IsKappaIntertwiner κ π A) (φ : SchwartzBruhat (GeneralLinear n F)) :
    twistedDistribution μ (smoothContragredient π) hdual (kappaTranspose hπa.1 hA) φ =
      twistedDistribution μ π hπa A (Hecke.TestFunction.inversion φ) := by
  let : μ.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self μ]
    infer_instance
  let T := Character.finiteRankIntegratedAction μ π hπa (Hecke.TestFunction.inversion φ)
  have hT : T.val.dualMap.range ≤ smoothVectors π.dual :=
    Character.integratedAction_dualMap_range_le_smoothVectors μ π hπa.1 _
  let AT : finiteRankEnd V := ⟨A ∘ₗ T.val, T.property.comp_left A⟩
  have hAT : AT.val.dualMap.range ≤ smoothVectors π.dual := by
    rintro _ ⟨ℓ, rfl⟩
    exact hT ⟨A.dualMap ℓ, rfl⟩
  have heq : (⟨(Character.finiteRankIntegratedAction μ (smoothContragredient π) hdual φ).val ∘ₗ
        kappaTranspose hπa.1 hA,
        (Character.finiteRankIntegratedAction μ (smoothContragredient π) hdual φ).property.comp_right
          _⟩ : finiteRankEnd (SmoothDual π)) =
      FiniteRankEnd.transposeOn AT (smoothVectors π.dual) hAT := by
    apply Subtype.ext
    ext ℓ v
    exact Hecke.integratedAction_smoothDualPairing μ π hπa.1 φ (kappaTranspose hπa.1 hA ℓ) v
  rw [twistedDistribution_apply, heq, FiniteRankEnd.trace_transposeOn, twistedDistribution_apply]
  exact FiniteRankEnd.trace_comp_of_hasNoetherianRange T.val T.property A

end Trace

end Langlands.BaseChange
