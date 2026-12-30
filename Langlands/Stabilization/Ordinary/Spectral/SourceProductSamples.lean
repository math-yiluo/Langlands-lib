import Langlands.Stabilization.Ordinary.Spectral.SourceDiscreteComparison

/-! # Sampling of local factors in products at a discrete level -/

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

open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

section Pullback

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  {D U : Submodule ℂ E} {D' U' : Submodule ℂ E'} {Y : Type} {ψ : U →ₗ[ℂ] Y → ℂ}

/-- Pull back an orbital spectrum. Surjectivity is used to lift the test
realizing the product with an invariant multiplier. -/
theorem OrbitalSpectrum.pullback (h : OrbitalSpectrum D U ψ)
    (p : U' →ₗ[ℂ] U) (hp : Function.Surjective p)
    (hd : ∀ x : U', (p x).val ∈ D → x.val ∈ D') :
    OrbitalSpectrum D' U' (ψ.comp p) := by
  obtain ⟨T, W, J, _, _, _, _, _, _, _, dt, _, _, _, _, _, _, L, e, ρ,
    χ, B, hj, horb, ha, hχ, hi, hm⟩ := h
  refine ⟨T, W, J, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, dt, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun j => (L j).comp p, e, ρ,
    χ, B, fun x hx => hd x (hj (p x) hx), fun j x => horb j (p x), ha, hχ, hi, ?_⟩
  intro x q hq hw
  obtain ⟨y, hy⟩ := hm (p x) q hq hw
  obtain ⟨z, rfl⟩ := hp y
  exact ⟨z, hy⟩

end Pullback

namespace DiscreteInduction.Diagram.Parameters

open CentralTranslation AdelicDiscrete DiscretePowers
universe w u v z r

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {K : Type} [Field K] [NumberField K] {Idx : Type u} {A : Diagram.{w,u} K Idx}
  (P : Parameters.{w,u,z} A) {Λ : Type v}

section Pullback

variable {P} {E E' Y : Type*} {ψ : E → Y → ℂ} {ω : Λ}
  {i : Idx} {p : P.Ω i → Λ} {t : ℝ} {g : E → (A.site i).Test}

theorem Sampled.precomp (h : P.Sampled ψ ω i p t g) (q : E' → E) :
    P.Sampled (ψ ∘ q) ω i p t (g ∘ q) := by
  induction h with
  | @mk i p t g s direct C active lower b lift child ih =>
    exact .mk s (fun f => direct (q f)) C (fun f => active (q f)) lower
      (fun c => b c ∘ q) (fun c f => lift c (q f)) ih

end Pullback

variable {i : Idx} {ν : P.Ω i} {t : ℝ}

/-- A component transform and orbital spectrum shared by all variations
indexed by the other factors. -/
def SampledComponent {E S : Type*} [AddCommGroup E] [Module ℂ E]
    (D U : Submodule ℂ E) (ν : P.Ω i) (t : ℝ) (g : S → U → (A.site i).Test) : Prop :=
  ∃ (Y : Type) (ψ : U →ₗ[ℂ] Y → ℂ), OrbitalSpectrum D U ψ ∧
    ∀ s, P.Sampled ψ ν i id t (g s)

theorem componentSamples_of_factors {M : (A.site i).data.Level}
    {B : Type*} [DecidableEq B] {H : B → Type*} [∀ v, AddCommGroup (H v)]
    [∀ v, Module ℂ (H v)] {Δ : Type*} {p : MultilinearMap ℂ H M.Tests}
    {allowed : (∀ v, H v) → Prop} {R : Δ → M.Tests →ₗ[ℂ] ℂ}
    {Q : ProductConditions p allowed R}
    (h : ∀ v, v ≠ Q.b → ∀ U ∈ Q.par v, P.SampledComponent (Q.D v) U ν t
      (fun f y => extend M (p.toLinearMap f v y.val))) : P.ComponentSamples Q ν t := h

variable {P}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C : SourceCentre X}
  {hα : X.α = Iso.refl X.G}
  {outside : Set (Distribution (rationalPoints X.G))} {I : Type} [Fintype I]
  {φ : (I → ℂˣ) → Distribution (rationalPoints X.G)}
  {W : Type} [Group W] [Fintype W] [MulAction W (I → ℂˣ)] {d : I → SourceFreeHeight C}
  {meas : ∀ z : centralPoints X.G, Measures X z} {J : Type}
  {b : Module.Basis J ℂ (sourceOver X {1})}
  {dt : Measure (I → Circle)} [dt.IsHaarMeasure] [dt.InnerRegular]

/-- An identification on a single free height suffices. The other factors
can change the family of global tests and its transfer lifts. -/
theorem sampledComponent_of_source
    {E S : Type*} [AddCommGroup E] [Module ℂ E] {D U : Submodule ℂ E}
    {g : S → U → (A.site i).Test} (hs : SourceLaurentFamily.{r} C hα outside φ d W)
    (a : SourceFreeHeight C) (H : SourceHeight X) (par : Set J)
    (hd : ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
        dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) (sourceOrbitForm C meas b z j) ρ)
    (p : U →ₗ[ℂ] sourceFreeComponent C hα a outside) (hp : Function.Surjective p)
    (hz : ∀ x : U, (p x).val ∈ C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par) →
      x.val ∈ D)
    (hg : ∀ s, ∃ (Good : ∀ j, (P.Ω j → P.Ω i) → ℝ → (C.compactTests → (A.site j).Test) → Prop)
      (u : C.compactTests → (A.site i).Test), P.SourceDescent C hα outside φ ν Good ∧
      Good i id t u ∧ ∀ x, g s x = u (p x).val) :
    P.SampledComponent D U ν t g := by
  refine ⟨I → ℂˣ, (sourceFreeTransform C hα a outside φ).comp p,
    (hs.orbitalSpectrum H par a hd).pullback p hp hz, fun s => ?_⟩
  obtain ⟨Good, u, h, hu, he⟩ := hg s
  rw [show g s = (fun f : sourceFreeComponent C hα a outside => u f.val) ∘ p from funext he]
  exact (h.sampled hs a (i := i) (p := id) (t := t) (g := u) hu).precomp p

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
