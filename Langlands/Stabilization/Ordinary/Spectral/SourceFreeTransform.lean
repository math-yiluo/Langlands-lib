import Langlands.Stabilization.Ordinary.Spectral.SourceFreeOrbit
import Langlands.Stabilization.Ordinary.Spectral.SourceDistributionComponent

/-! # Admissible traces on the spectral kernel at a height modulo torsion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)

theorem fullSourceRow_pull {ω : centralPoints X.G → ℂ}
    {U : Distribution (rationalPoints X.G)} (hu : U ∈ sourceCharacterSpan.{v} C ω)
    (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel) (f : C.compactTests) :
    fullSourceRow C hα U (sourcePull C k f) = ω k * fullSourceRow C hα U f := by
  rw [fullSourceRow_apply, fullSourceRow_apply, mul_finsum]
  refine finsum_congr fun q => ?_
  exact sourceTraceSpan_pull C hα q (sourceCharacterSpan_slice C hα q hu) k hk f

variable (a : SourceFreeHeight C) (outside : Set (Distribution (rationalPoints X.G)))

theorem sourceFreeComponent_pull
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω)
    (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel)
    (f : sourceFreeComponent C hα a outside) :
    sourcePull C k f.val ∈ sourceFreeComponent C hα a outside := by
  constructor
  · intro x hx
    rw [sourcePull_apply]
    apply f.property.1
    change (ordinaryChart X.D.reductive).linear (Additive.ofMul k.val) = 0 at hk
    unfold sourceFreeClass sourceHeightClass at *
    rwa [height_mul_left, hk, add_zero]
  · apply (mem_sourceSpectralTests C).mpr
    rintro _ ⟨U, hu, rfl⟩
    obtain ⟨ω, hω⟩ := ho U hu
    rw [fullSourceRow_pull C hα hω k hk,
      (mem_sourceSpectralTests C).mp f.property.2 _ ⟨U, hu, rfl⟩, mul_zero]

variable {T Y : Type} (φ : Y → Distribution (rationalPoints X.G))

/-- Evaluate distributions on the sum of compact representative slices of a component test. -/
abbrev sourceFreeTransform : sourceFreeComponent C hα a outside →ₗ[ℂ] Y → ℂ :=
  LinearMap.pi fun y => (fullSourceRow C hα (φ y)).comp (sourceFreeComponent C hα a outside).subtype

theorem sourceFreeTransform_apply (f : sourceFreeComponent C hα a outside) (y : Y) :
    sourceFreeTransform C hα a outside φ f y = fullSourceRow C hα (φ y) f.val := rfl

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [PreconnectedSpace T] (e : T → Y)

theorem Torus.common_scalar_on_submodule {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Submodule ℂ E) (r : E → E) (hs : ∀ f : A, r f ∈ A)
    (hr : ∀ f : A, ∃ n : ℕ, 0 < n ∧ r^[n] f.val = f.val)
    (ψ : T → E →ₗ[ℂ] ℂ) (hp : ∀ f : A, Torus.IsCharacterSum (fun t => ψ t f.val))
    (ha : ∀ t, ∃ c : ℂ, ∀ f : A, ψ t (r f.val) = c * ψ t f.val) :
    ∃ c : ℂ, ∀ t (f : A), ψ t (r f.val) = c * ψ t f.val := by
  let s : A → A := fun f => ⟨_, hs f⟩
  refine Torus.common_scalar_of_periodic (fun t => (ψ t).comp A.subtype) hp s ?_ ha
  intro f
  obtain ⟨n, hn, he⟩ := hr f
  refine ⟨n, hn, Subtype.ext ?_⟩
  have hc : Function.Semiconj A.subtype s r := fun _ => rfl
  exact ((hc.iterate_right n) f).trans he

theorem sourceFreeTransform_scalar
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω)
    (hi : ∀ t, ∃ ω, φ (e t) ∈ sourceCharacterSpan.{v} C ω)
    (hp : ∀ f : sourceFreeComponent C hα a outside,
      Torus.IsCharacterSum (fun t => fullSourceRow C hα (φ (e t)) f.val))
    (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel) :
    ∃ c : ℂ, ∀ t (f : sourceFreeComponent C hα a outside),
      fullSourceRow C hα (φ (e t)) (sourcePull C k f.val) =
        c * fullSourceRow C hα (φ (e t)) f.val := by
  refine Torus.common_scalar_on_submodule (E := ↥C.compactTests)
    (sourceFreeComponent C hα a outside) (sourcePull C k)
    (sourceFreeComponent_pull C hα a outside ho k hk) (fun f => sourcePull_periodic C k hk f.val)
    (fun t => fullSourceRow C hα (φ (e t))) hp ?_
  intro t
  obtain ⟨ω, hω⟩ := hi t
  exact ⟨ω k, fun f => fullSourceRow_pull C hα hω k hk f.val⟩

theorem sourceFreeExpansion_of_distributions [MeasurableSpace T] (dt : Measure T)
    (meas : ∀ z : centralPoints X.G, Measures X z)
    {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω)
    (hi : ∀ t, ∃ ω, φ (e t) ∈ sourceCharacterSpan.{v} C ω)
    (hp : ∀ f : sourceFreeComponent C hα a outside,
      Torus.IsCharacterSum (fun t => fullSourceRow C hα (φ (e t)) f.val))
    (hd : ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
        dt e (sourceFreeTransform C hα a outside φ) (sourceOrbitForm C meas b z j) ρ) :
    SourceFreeExpansion C meas b a dt e (sourceFreeTransform C hα a outside φ) := by
  refine ⟨fun f => f.property.1, fun k hk => ?_, hd⟩
  obtain ⟨c, hc⟩ := sourceFreeTransform_scalar C hα a outside φ e ho hi hp k hk
  exact ⟨c, fun f => ⟨⟨_, sourceFreeComponent_pull C hα a outside ho k hk f⟩, rfl, fun t => hc t f⟩⟩

end Langlands.Stabilization.Ordinary.Spectral
