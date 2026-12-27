import Langlands.Stabilization.Ordinary.Spectral.HeightForms
import Langlands.Stabilization.Ordinary.Spectral.PeriodizedCorrection

/-! # The ordinary source quotient in logarithmic and valuation coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Schwartz
open Langlands.Hecke Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (hα : M.α = Iso.refl M.G)

/-- The ordinary source quotient changes coordinates by leaving its tests unchanged. -/
def ordinaryClassEquiv :
    (sourceChart M).almost.Q ≃ₗ[ℂ] (ordinarySourceChart M hα).almost.Q :=
  Submodule.Quotient.equiv _ _ (ordinaryTestEquiv M.D.reductive hα) (by
    ext φ
    obtain ⟨ψ, rfl⟩ := (ordinaryTestEquiv M.D.reductive hα).surjective φ
    rw [Submodule.mem_map_equiv]
    simp only [LinearEquiv.symm_apply_apply, Tests.kernel, Submodule.mem_iInf,
      LinearMap.mem_ker]
    exact forall_congr' fun i =>
      iff_of_eq (congrArg (· = 0) (ordinarySourceChart_orbital M hα i ψ)).symm)

theorem ordinaryClassEquiv_classOf (φ : (twistedHeight M.α).ac) :
    ordinaryClassEquiv hα ((sourceChart M).almost.classOf φ) =
      (ordinarySourceChart M hα).almost.classOf (ordinaryTestEquiv M.D.reductive hα φ) := rfl

theorem ordinaryClassEquiv_eval (i : Regular M.α) (a : (sourceChart M).almost.Q) :
    (ordinarySourceChart M hα).almost.eval i (ordinaryClassEquiv hα a) =
      (sourceChart M).almost.eval i a := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  exact ordinarySourceChart_orbital M hα i φ

theorem ordinaryClassEquiv_ofCompact (c : M.tests.Q) :
    ordinaryClassEquiv hα ((sourceChart M).ofCompact c) =
      (ordinarySourceChart M hα).ofCompact c := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ c
  rfl

theorem ordinaryClassEquiv_component (x : HeightImage M.α) (a : (sourceChart M).almost.Q) :
    (ordinarySourceChart M hα).component (ordinaryLogEquiv M.D.reductive hα x)
      (ordinaryClassEquiv hα a) = (sourceChart M).component x a := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg M.tests.classOf (ordinaryChart_slice M.D.reductive hα x φ)

theorem ordinaryClassEquiv_coefficient (T : M.tests.Q →ₗ[ℂ] ℂ)
    (a : (sourceChart M).almost.Q) :
    classCoefficient (ordinarySourceChart M hα) T (ordinaryClassEquiv hα a) =
      fun l => classCoefficient (sourceChart M) T a ((ordinaryLogEquiv M.D.reductive hα).symm l) := by
  funext l
  obtain ⟨x, rfl⟩ := (ordinaryLogEquiv M.D.reductive hα).surjective l
  rw [AddEquiv.symm_apply_apply]
  exact congrArg T (ordinaryClassEquiv_component hα x a)

theorem ordinaryClassEquiv_rapid (T : M.tests.Q →ₗ[ℂ] ℂ) (a : (sourceChart M).almost.Q) :
    T ∈ rapidCharacters (ordinarySourceChart M hα) (ordinaryClassEquiv hα a) ↔
      RapidlyDecreasing (classCoefficient (sourceChart M) T a) := by
  change Rapid (L := (valuationLattice M.G).toIntSubmodule)
    (classCoefficient (ordinarySourceChart M hα) T (ordinaryClassEquiv hα a)) ↔ _
  rw [ordinaryClassEquiv_coefficient]
  exact (ordinaryLogEquiv_rapid M.D.reductive hα _).symm

theorem ordinaryClassEquiv_schwartz (temp : Set (M.tests.Q →ₗ[ℂ] ℂ))
    (a : (sourceChart M).almost.Q) :
    IsSchwartzClass (ordinarySourceChart M hα) temp (ordinaryClassEquiv hα a) ↔
      IsSchwartzClass (sourceChart M) temp a := by
  refine forall_congr' fun T => forall_congr' fun _ => ?_
  exact (rapid_iff_linear _).symm.trans (ordinaryClassEquiv_rapid hα T a)

theorem ordinaryLogEquiv_linear (g : rationalPoints M.G) :
    ordinaryLogEquiv M.D.reductive hα ((twistedHeight M.α).linear (Additive.ofMul g)) =
      (ordinaryChart M.D.reductive).linear (Additive.ofMul g) := by
  have h := ordinaryLogEquiv_height M.D.reductive hα g
  change ordinaryLogEquiv M.D.reductive hα
      (0 + (twistedHeight M.α).linear (Additive.ofMul g)) =
    0 + (ordinaryChart M.D.reductive).linear (Additive.ofMul g) at h
  rwa [zero_add, zero_add] at h

variable (Z : Subgroup (rationalPoints M.G))

theorem ordinaryLogEquiv_projection :
    IsHeightProjection (twistedHeight M.α) Z
      ((QuotientAddGroup.mk' (centralPeriods (ordinaryChart M.D.reductive) Z)) ∘
        ordinaryLogEquiv M.D.reductive hα) := by
  intro x y
  rw [Function.comp_apply, Function.comp_apply, isHeightProjection_mk]
  refine exists_congr fun z => ?_
  rw [← ordinaryLogEquiv_linear hα z.val, ← map_add, EmbeddingLike.apply_eq_iff_eq]

theorem ordinaryTestEquiv_coset (φ : (twistedHeight M.α).ac) :
    ordinaryTestEquiv M.D.reductive hα φ ∈ cosetTests (ordinaryChart M.D.reductive)
      (QuotientAddGroup.mk' (centralPeriods (ordinaryChart M.D.reductive) Z)) ↔
    φ ∈ cosetTests (twistedHeight M.α)
      (QuotientAddGroup.mk' (centralPeriods (twistedHeight M.α) Z)) := by
  let e := ordinaryLogEquiv M.D.reductive hα
  let q := QuotientAddGroup.mk' (centralPeriods (ordinaryChart M.D.reductive) Z)
  let p := QuotientAddGroup.mk' (centralPeriods (twistedHeight M.α) Z)
  have he (x : HeightImage M.α) (g : rationalPoints M.G) :
      q (e x) = q ((ordinaryChart M.D.reductive).height g) ↔
        p x = p ((twistedHeight M.α).height g) := by
    rw [← ordinaryLogEquiv_height M.D.reductive hα]
    exact (ordinaryLogEquiv_projection hα Z x _).trans
      (isHeightProjection_mk (twistedHeight M.α) Z x _).symm
  constructor
  · intro h x
    obtain ⟨f, hf⟩ := h (e x)
    exact ⟨f, fun g hg => hf g ((he x g).mpr hg)⟩
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, hf⟩ := h x
    exact ⟨f, fun g hg => hf g ((he x g).mp hg)⟩

theorem ordinaryClassEquiv_coset (a : (sourceChart M).almost.Q) :
    ordinaryClassEquiv hα a ∈ cosetClasses (ordinarySourceChart M hα)
      (QuotientAddGroup.mk' (centralPeriods (ordinaryChart M.D.reductive) Z)) ↔
    a ∈ cosetClasses (sourceChart M)
      (QuotientAddGroup.mk' (centralPeriods (twistedHeight M.α) Z)) := by
  constructor
  · rintro ⟨⟨φ, hφ⟩, he⟩
    obtain ⟨ψ, rfl⟩ := (ordinaryTestEquiv M.D.reductive hα).surjective φ
    exact ⟨⟨ψ, (ordinaryTestEquiv_coset hα Z ψ).mp hφ⟩, (ordinaryClassEquiv hα).injective he⟩
  · rintro ⟨⟨φ, hφ⟩, rfl⟩
    exact ⟨⟨_, (ordinaryTestEquiv_coset hα Z φ).mpr hφ⟩, rfl⟩

theorem ordinaryClassEquiv_periodizable {Z : Subgroup (rationalPoints M.G)}
    (ω : SmoothUnitaryCharacter Z) (temp : Set (M.tests.Q →ₗ[ℂ] ℂ)) (a : (sourceChart M).almost.Q) :
    ordinaryClassEquiv hα a ∈ periodizableClasses (ordinarySourceChart M hα) ω temp ↔
    a ∈ cosetClasses (sourceChart M)
      (QuotientAddGroup.mk' (centralPeriods (twistedHeight M.α) Z)) ∧
      IsSchwartzClass (sourceChart M) (matchingForms (sourceChart M) Z ω.toMonoidHom temp) a :=
  and_congr (ordinaryClassEquiv_coset hα Z a) (ordinaryClassEquiv_schwartz hα _ a)

end Langlands.Stabilization.Ordinary.Spectral
