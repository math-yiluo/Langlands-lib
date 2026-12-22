import Langlands.Stabilization.Ordinary.Spectral.CharacterAction
import Langlands.TraceFormula.Ordinary.ProjectedTrace
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Selection by powers inside a centrally projected trace -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open MeasureTheory Filter Topology Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe u v w

namespace TraceFamily

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]
  (B : TraceFamily.{u,v,w} H) (s : Set (UnitaryClass.{u,v} H))
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

omit [BorelSpace H] [SecondCountableTopology H] [IsFiniteMeasureOnCompacts μ] in
/-- The approximation witnesses for a spectral set work on any subset. -/
theorem estimated_subset {r : Set (UnitaryClass.{u,v} H)} (hr : r ⊆ s) (f : C_c(H, ℂ))
    (he : B.Estimated s μ f) : B.Estimated r μ f := by
  intro i
  have hle : selectedSpan ((B.term i).parts r) ≤ selectedSpan ((B.term i).parts s) := by
    apply closure_mono
    change (⨆ E : (B.term i).parts r, E.val.val) ≤ (⨆ E : (B.term i).parts s, E.val.val)
    exact iSup_le fun E => le_iSup_of_le (⟨E.val, hr E.property⟩ : (B.term i).parts s) le_rfl
  obtain ⟨a, d, M, C, hM, hC, ha, hd, hb, he'⟩ := he i
  have h (n : ℕ) : translateSpace (B.term i).ρ (selectedSpan ((B.term i).parts r)) (a n) ≤
      translateSpace (B.term i).ρ (selectedSpan ((B.term i).parts s)) (a n) :=
    fun _ hx => ⟨hle hx.1, hx.2⟩
  refine ⟨a, d, M, C, hM, hC, ha, ?_, ?_, he'⟩
  · intro n
    have := hd n
    exact Module.Finite.of_injective (Submodule.inclusion (h n)) (Submodule.inclusion_injective _)
  · intro n
    have := hd n
    exact (Nat.cast_le.mpr (Submodule.finrank_mono (h n))).trans (hb n)

private theorem power_limit {X : Type*} (a b : X → ℂ) (r : Set X) (ha : Summable a)
    (hone : ∀ x ∈ r, a x ≠ 0 → b x = 1)
    (hlt : ∀ x ∉ r, a x ≠ 0 → ‖b x‖ < 1) :
    Tendsto (fun n : ℕ => ∑' x, a x * b x ^ n) atTop (𝓝 (∑' x : r, a x)) := by
  rw [tsum_subtype r a]
  refine tendsto_tsum_of_dominated_convergence ha.norm ?_ (Eventually.of_forall ?_)
  · intro x
    by_cases hz : a x = 0
    · simp [Set.indicator, hz]
    by_cases hx : x ∈ r
    · simp [hx, hone x hx hz]
    · simpa [hx] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt x hx hz)).const_mul (a x)
  · intro n x
    by_cases hz : a x = 0
    · simp [hz]
    rw [norm_mul, norm_pow]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply pow_le_one₀ (norm_nonneg _)
    by_cases hx : x ∈ r
    · simp [hone x hx hz]
    · exact (hlt x hx hz).le

variable [IsTopologicalGroup H] [Measure.IsMulLeftInvariant μ]
  {Z : Subgroup H} (Γ : Subgroup Z) (ζ : Z →* Circle)
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (η : Measure (LeftQuotient Γ)) [IsProbabilityMeasure η]

/-- The projected trace of a subfamily is obtained by letting the multipliers
on the other characters tend to zero. The peak bounds are needed only on the
nonzero summands of the original test. -/
theorem projected_limit (hZ : Z ≤ Subgroup.center H) (hΓ : B.TrivialOn Γ)
    (hη : ∀ z : Z, MeasurePreserving (rightTranslate Γ z) η η)
    (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1)
    (f : C_c(H, ℂ)) (g : ℕ → C_c(H, ℂ)) (he : B.Estimated s μ f)
    (hg : ∀ n, B.Estimated s μ (g n)) (r : Set (UnitaryClass.{u,v} H))
    (β : B.centralSupport s ζ → ℂ)
    (hp : ∀ n (π : B.centralSupport s ζ),
      π.val.character μ (g n) = β π ^ n * π.val.character μ f)
    (hone : ∀ π : B.centralSupport s ζ, π.val ∈ r → π.val.character μ f ≠ 0 → β π = 1)
    (hlt : ∀ π : B.centralSupport s ζ, π.val ∉ r → π.val.character μ f ≠ 0 → ‖β π‖ < 1) :
    Tendsto (fun n => B.projected s Γ ζ μ (g n) η) atTop
      (𝓝 (B.projected (s ∩ r) Γ ζ μ f η)) := by
  let S := B.centralSupport s ζ
  let t : Set S := {π | π.val ∈ r}
  let a (π : S) := B.coefficient π * π.val.character μ f
  have hsum : Summable a :=
    (B.projected_expansion s Γ ζ μ f η hZ hΓ hη cζ hζ he).2.summable
  have hchar (π : S) (h : a π ≠ 0) : π.val.character μ f ≠ 0 :=
    fun hz => h (by simp [a, hz])
  have hlim := power_limit a β t hsum (fun π h hz => hone π h (hchar π hz))
    (fun π h hz => hlt π h (hchar π hz))
  have eqn (n : ℕ) : B.projected s Γ ζ μ (g n) η = ∑' π : S, a π * β π ^ n := by
    rw [← (B.projected_expansion s Γ ζ μ (g n) η hZ hΓ hη cζ hζ (hg n)).2.tsum_eq]
    apply tsum_congr
    intro π
    rw [hp]
    simp only [a, mul_assoc, mul_comm (β π ^ n)]
  let e : t ≃ B.centralSupport (s ∩ r) ζ := {
    toFun := fun π => ⟨π.val.val, ⟨⟨π.val.property.1.1, π.property⟩, π.val.property.1.2⟩,
      π.val.property.2⟩
    invFun := fun π => ⟨⟨π.val, ⟨π.property.1.1.1, π.property.1.2⟩, π.property.2⟩, π.property.1.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have heq : (∑' π : t, a π) = B.projected (s ∩ r) Γ ζ μ f η := by
    rw [← (B.projected_expansion (s ∩ r) Γ ζ μ f η hZ hΓ hη cζ hζ
      (B.estimated_subset s μ Set.inter_subset_left f he)).2.tsum_eq]
    exact e.tsum_eq (fun π => B.coefficient π * π.val.character μ f)
  simp_rw [eqn, ← heq]
  exact hlim

end TraceFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace CentralDatum

attribute [local instance] invariant finite

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {T : (InfiniteAdelicGroupPoints F G → ℂ) →ₗ[ℂ] (InfiniteAdelicGroupPoints F G → ℂ)}
  (A : CentralDatum F G)

local notation "H" => normOneSubgroup F G
local notation "Z" => CentralFibre.kernel (CentralDatum.Z A)
local notation "χ" => MonoidHom.comp (CentralDatum.ζ A) (CentralFibre.inclusion (CentralDatum.Z A))

/-- A norm-one representative of the result of applying the multiplier
`n` times to the projected test. -/
def powerLift (hT : A.D.PreservesArch T) (n : ℕ) : Module.End ℂ A.D.normOne :=
  A.normOneSection.comp ((A.projectedAction hT ^ n).comp A.project.rangeRestrict)

theorem project_powerLift (hT : A.D.PreservesArch T) (n : ℕ) (f : A.D.normOne) :
    A.project (A.powerLift hT n f) = ((A.projectedAction hT ^ n) (A.project.rangeRestrict f)).val :=
  A.project_normOneSection _

variable [LocallyOfFiniteType G.X.hom]

/-- A multiplier on the archimedean functions isolates the indicated part
of a projected family of traces. -/
theorem projected_power_limit (hT : A.D.PreservesArch T) (hG : IsConnectedReductive G)
    (B : TraceFamily.{0,v,w} H) (s r : Set (UnitaryClass.{0,v} H))
    (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν)
    (Γ : Subgroup Z) [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (dm : Measure (LeftQuotient Γ)) [IsProbabilityMeasure dm] (hΓ : B.TrivialOn Γ)
    (hdm : ∀ z : Z, MeasurePreserving (rightTranslate Γ z) dm dm) (hχ : ∀ a : Γ, χ a = 1)
    (f : A.D.normOne) (he : B.Estimated s m f.val)
    (hg : ∀ n, B.Estimated s m (A.powerLift hT n f).val)
    (β : B.centralSupport s χ → ℂ)
    (hs : ∀ π : B.centralSupport s χ, A.D.ArchScalar T π.val.model.onSpace (β π))
    (hone : ∀ π : B.centralSupport s χ, π.val ∈ r → π.val.character m f.val ≠ 0 → β π = 1)
    (hlt : ∀ π : B.centralSupport s χ, π.val ∉ r → π.val.character m f.val ≠ 0 → ‖β π‖ < 1) :
    Tendsto (fun n => B.projected s Γ χ m (A.powerLift hT n f).val dm) atTop
      (𝓝 (B.projected (s ∩ r) Γ χ m f.val dm)) := by
  have hZ : Z ≤ Subgroup.center H := fun _ hz => Subgroup.mem_center_iff.mpr fun h =>
    Subtype.ext (Subgroup.mem_center_iff.mp (A.central hz) h.val)
  have hc : Continuous χ := A.continuous.comp
    (show Continuous (CentralFibre.inclusion A.Z) from
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine B.projected_limit s m Γ χ dm hZ hΓ hdm hc hχ f.val _ he hg r β ?_ hone hlt
  intro n π
  have ht := B.traceable s m f.val he ⟨π.val, π.property.1⟩
  exact (A.character_projectedAction_pow hT hG m hν π.val π.property.2 (hs π) n ht
    (A.project_powerLift hT n f)).2

end CentralDatum

end Langlands.TraceFormula.Ordinary
