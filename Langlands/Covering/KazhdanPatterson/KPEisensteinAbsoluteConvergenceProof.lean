import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionMajorant
import Langlands.Global.AdelicGLIwasawaSummability

/-! # Compact-uniform absolute convergence of the Kazhdan–Patterson series -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The spherical bound for a section gives one summable majorant for its
Eisenstein family on each compact subset of the cover. -/
theorem exists_kpEisensteinSummableMajorant_of_sphericalBound
    {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
    {A : Type w} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {l : Fin r → ℝ} {f : D.cocycle.Extension → ℂ}
    (hl : IsKPEisensteinDominant l) (hf : HasKPEisensteinSphericalBound D l f)
    (C : Set D.cocycle.Extension) (hC : @IsCompact _ D.adelicTopology C) :
    ∃ b : RationalParabolicCosets K (BlockShape.singletons r) → ℝ, Summable b ∧
      ∀ γ, ∀ g ∈ C, ‖f (σ (Quotient.out γ) * g)‖ ≤ b γ := by
  let := D.adelicTopology
  let s (j : Fin r) := l j + borelRho r j
  let p := kpNumberFieldAdelicProjection D
  obtain ⟨M, hM, hbound⟩ := hf
  obtain ⟨N, _, hN⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r s
    (hC.image (kpNumberFieldAdelicProjection_continuous D hOpen hπ))
  refine ⟨fun γ => (M * N) * iwasawaWeight K r s (AdelicGL.rational K r (Quotient.out γ)),
    (adelicBorelWeight_summable K r l hl).mul_left (M * N), ?_⟩
  intro γ g hg
  let a := AdelicGL.rational K r (Quotient.out γ)
  have hproj : p (σ (Quotient.out γ) * g) = a * p g := by
    rw [map_mul]
    exact congrArg (· * p g) (hσ (Quotient.out γ))
  have hright := hN a (p g) ⟨g, hg, rfl⟩
  calc
    _ ≤ M * iwasawaWeight K r s (p (σ (Quotient.out γ) * g)) := hbound _
    _ = M * iwasawaWeight K r s (a * p g) := by rw [hproj]
    _ ≤ M * (N * iwasawaWeight K r s a) := mul_le_mul_of_nonneg_left hright hM.le
    _ = _ := (mul_assoc _ _ _).symm

/-- Absolute convergence on the strict chamber is uniform on compact subsets
of the cover. -/
theorem kpEisensteinAbsoluteConvergence : KPEisensteinAbsoluteConvergence.{u, w} := by
  intro K _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl hdom f hf C hC
  exact exists_kpEisensteinSummableMajorant_of_sphericalBound D hOpen hπ σ hσ hdom
    (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf) C hC

end Langlands.KazhdanPatterson
