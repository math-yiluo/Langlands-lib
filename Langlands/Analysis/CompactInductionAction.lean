import Langlands.Analysis.CompactSectionAction
import Langlands.Representation.Archimedean.ModularCompactQuotientMeasure
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space

/-! # Unitary coinduction in a common compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped InnerProductSpace ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.Analysis
open Langlands.Archimedean Langlands.HarishChandraSchwartz

variable {G F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {P K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsHaarMeasure ν]
  (τ : ContRepresentation ℂ (P ⊓ K : Subgroup G) F)

local instance : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
local instance : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))

local notation "Sec" => τ.coindV (subgroupInclusionHom inf_le_right)

/-- Continuous compact sections as vectors in the ambient `L²` space. -/
def compactSectionMap : Sec →L[ℂ] Lp F 2 ν :=
  (ContinuousMap.toLp 2 ν ℂ).comp (Sec).subtypeL

/-- Only the restriction of the inducing representation to `P ∩ K` enters this space. -/
abbrev compactInductionSpace : Submodule ℂ (Lp F 2 ν) :=
  (compactSectionMap ν τ).range.topologicalClosure

local notation "H" => compactInductionSpace ν τ

/-- The compact realization of a continuous section. -/
def compactSectionVector : Sec →L[ℂ] H :=
  (compactSectionMap ν τ).codRestrict H fun f =>
    Submodule.le_topologicalClosure _ ⟨f,rfl⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem compactSectionVector_dense : DenseRange (compactSectionVector ν τ) := by
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change x.val ∈ closure (Subtype.val '' Set.range (compactSectionVector ν τ))
  refine closure_mono ?_ (show x.val ∈ closure (Set.range (compactSectionMap ν τ)) from x.property)
  rintro _ ⟨f,rfl⟩
  exact ⟨_,⟨f,rfl⟩,rfl⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem compactSectionVector_ae (f : Sec) :
    (compactSectionVector ν τ f).val =ᵐ[ν] f.val :=
  ContinuousMap.coeFn_toLp ν f.val

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem norm_sq_lintegral_section (f : Sec) :
    ‖compactSectionVector ν τ f‖ =
      ((∫⁻ k : K, ‖f.val k‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / (2 : ℝ))).toReal := by
  change ‖(compactSectionVector ν τ f).val‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae (compactSectionVector_ae ν τ f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      f.val.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

variable [LocallyCompactSpace P] {π : ContRepresentation ℂ P F}
  (hPK : IsIwasawaPair P K) (hP : IsClosed (P : Set G))
  (hG : ∀ g : G, modularCharacter g = 1)
  (hmod : ∀ (p : P) (v : F), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)

local notation "Full" => π.coindV (subgroupSubtypeHom P)

include hPK hP hG hmod in
private theorem compact_integral_invariant (f : Full) (y : G) :
    (∫⁻ k : K, ‖f.val (k.val * y)‖ₑ ^ (2 : ℕ) ∂ν) =
      ∫⁻ k : K, ‖f.val k.val‖ₑ ^ (2 : ℕ) ∂ν := by
  let φ : G → ℝ≥0∞ := fun g => ‖f.val g‖ₑ ^ (2 : ℕ)
  have hφ : Measurable φ := (f.val.continuous.enorm.measurable.pow_const 2)
  have hc (p : P) (g : G) : φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g := by
    have he : f.val (p.val * g) = π p (f.val g) := (π.mem_coindV _ _).mp f.property p g
    unfold φ
    rw [he, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hmod,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have he := lintegral_compact_mul_right_of_modularCovariance hPK hP hK ν hφ hc y
  rw [hG, ENNReal.coe_one, one_mul] at he
  exact he

variable [CompleteSpace F]
  (hτ : ∀ m : (P ⊓ K : Subgroup G), τ m = π (Subgroup.inclusion inf_le_left m))
  (hπ : Continuous fun x : P × F => π x.1 x.2)

include hPK hP hG hmod hτ hπ in
/-- The common compact realization of normalized induction. For each compact
section the full section represents all its right translates, with the same
compact vector for any inducing action agreeing with `τ`. -/
theorem exists_compactInductionAction :
    ∃ σ : G →* H →L[ℂ] H, IsContinuousRepresentation σ ∧
      (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      ∀ w : Sec, ∃ f : C(G,F),
        (∀ k : K, f k.val = w.val k) ∧
        (∀ g : G, ∀ᵐ k ∂ν, (σ g (compactSectionVector ν τ w)).val k = f (k.val * g)) ∧
        ∀ (p : P) (g : G), f (p.val * g) = π p (f g) := by
  have hs : Function.Surjective fun x : P × K => (x.1 : G) * (x.2 : G) := by
    intro g
    obtain ⟨p,hp,k,hk,he⟩ := hPK g
    exact ⟨(⟨p,hp⟩,⟨k,hk⟩),he.symm⟩
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let e : Full ≃L[ℂ] Sec := (coindRestrictCompactEquiv hτ hs hP hK hπ).toContinuousLinearEquiv
  let L : Full →L[ℂ] H := (compactSectionVector ν τ).comp e.toContinuousLinearMap
  let ρ : G →* Module.End ℂ Full := (π.coind (subgroupSubtypeHom P)).toRepresentation ℂ G _
  have hd : DenseRange L.toLinearMap :=
    (compactSectionVector_dense ν τ).comp e.surjective.denseRange (compactSectionVector ν τ).continuous
  have hn (g : G) (f : Full) : ‖L.toLinearMap (ρ g f)‖ = ‖L.toLinearMap f‖ := by
    change ‖compactSectionVector ν τ (e (ρ g f))‖ = ‖compactSectionVector ν τ (e f)‖
    rw [norm_sq_lintegral_section, norm_sq_lintegral_section]
    exact congrArg (fun r : ℝ≥0∞ => (r ^ (1 / (2 : ℝ))).toReal)
      (compact_integral_invariant ν hPK hP hG hmod f g)
  refine ⟨sectionAction ρ L.toLinearMap hd hn, sectionAction_continuous _ _ _ _ ?_,
    sectionAction_inner _ _ _ _, ?_⟩
  · intro f
    apply L.continuous.comp
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun x : G × G => f.val (x.2 * x.1)
    exact f.val.continuous.comp (continuous_snd.mul continuous_fst)
  · intro w
    obtain ⟨f, rfl⟩ := e.surjective w
    refine ⟨f.val, fun _ => rfl, fun g => ?_, (π.mem_coindV _ _).mp f.property⟩
    change ∀ᵐ k ∂ν, (sectionAction ρ L.toLinearMap hd hn g (L.toLinearMap f)).val k = _
    rw [sectionAction_apply]
    exact compactSectionVector_ae ν τ (e (ρ g f))

end Langlands.Analysis
