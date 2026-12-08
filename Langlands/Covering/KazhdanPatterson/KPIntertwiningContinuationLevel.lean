import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationDomains
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel

/-!
# Finite level of continued Kazhdan–Patterson intertwiners

The scalar identity theorem extends the right invariance of the compact-picture
integral from the convergence chamber to its domain of holomorphy.
-/

open Filter MeasureTheory NumberField
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open scoped Manifold Topology

universe u v

namespace Langlands.Covering.GenuineAutomorphic

/-- Every member of the family over `D` is right invariant under the same finite-level
neighbourhood of the identity. -/
def HasUniformFiniteLevel {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v}
    [Group E] [TopologicalSpace E] {α : Type*} (p : E →* AdelicGL K r)
    (M : α → E → ℂ) (D : Set α) : Prop :=
  ∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (p k) = 1 →
    ∀ ν ∈ D, ∀ g, M ν (g * k) = M ν g

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  {U : UnipotentLiftFamily p s} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {w : Equiv.Perm (Fin r)} {f : E → ℂ} {M : (Fin r → ℂ) → E → ℂ}
  {D : Set (Fin r → ℂ)}

/-- A continued intertwiner equals the compact-picture integral in a sufficiently
regular chamber. -/
theorem IsKPIntertwiningContinuation.eq_borelFlatIntertwiningInCompactPicture
    (hM : IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μ w) w f M) :
    ∃ R : ℝ, ∀ ν, IsKPRegularParameter R ν → ∀ g,
      M ν g = borelFlatIntertwiningInCompactPicture U μ w ν f g := by
  obtain ⟨R, hR⟩ := hM
  refine ⟨R, fun ν hν g => ?_⟩
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hI := hR ν hν _ (isFlatBorelFamily_flatBorelFamily p f) g t ht
  change _ = borelHeightCharacter (ν ∘ w.symm) t * M ν g at hI
  rw [borelFlatIntertwiningInCompactPicture_eq U μ w ν f ht, hI, ← mul_assoc,
    inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]

/-- A right symmetry of the section over the standard compact subgroup persists
on the holomorphy domain of its continued intertwiner. -/
theorem IsKPIntertwiningContinuation.right_invariant_of_mem_standardCompact
    (hM : IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μ w) w f M)
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) D)
    {k : E} (hk : p k ∈ standardCompact K r) (hf : ∀ x, f (x * k) = f x) :
    ∀ ν ∈ D, ∀ g, M ν (g * k) = M ν g := by
  obtain ⟨R, hR⟩ := hM.eq_borelFlatIntertwiningInCompactPicture
  have htranslate : (fun x => f (x * k)) = f := funext hf
  intro ν hν g
  refine (eqOn_borelFlatIntertwiningContinuation_comp_right_of_mem_standardCompact
    U μ w f g hk (isOpen_setOf_isKPRegularParameter (r := r) R)
    (nonempty_setOf_isKPRegularParameter r R) (hm g) (hm (g * k)) ?_ ?_ hν).symm
  · intro z hz
    rw [htranslate]
    exact hR z hz g
  · intro z hz
    exact hR z hz (g * k)

/-- One finite-level neighbourhood works for the continued values at every
parameter in the holomorphy domain. -/
theorem IsKPIntertwiningContinuation.hasUniformFiniteLevel
    (hM : IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μ w) w f M)
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) D)
    (hp : Continuous p) (hf : HasFiniteLevel p f) : HasUniformFiniteLevel p M D := by
  unfold HasUniformFiniteLevel
  filter_upwards [hf, eventually_mem_standardCompact hp] with k hf' hk hinf
  exact hM.right_invariant_of_mem_standardCompact hm (hk hinf) (hf' hinf)

/-- The continued compact-picture intertwiner preserves finite level. -/
theorem IsKPIntertwiningContinuation.hasFiniteLevel
    (hM : IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μ w) w f M)
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) D)
    (hp : Continuous p) (hf : HasFiniteLevel p f) {ν : Fin r → ℂ} (hν : ν ∈ D) :
    HasFiniteLevel p (M ν) := by
  have hlevel := hM.hasUniformFiniteLevel hm hp hf
  unfold HasUniformFiniteLevel at hlevel
  filter_upwards [hlevel] with k hk hinf
  exact hk hinf ν hν

end Langlands.KazhdanPatterson
