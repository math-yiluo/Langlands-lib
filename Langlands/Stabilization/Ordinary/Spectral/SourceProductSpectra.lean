import Langlands.Stabilization.Ordinary.Spectral.SourceProducts

/-! # Spectra of products of supported source tests -/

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

attribute [local instance] sourceSupportedGroup
open CentralTranslation
universe w u z r l

namespace SourceFactor

/-- The component data for orbital expansion on the ambient compact tests.
Each central class needs one representative at the given free height. -/
structure Densities (L : SourceFactor.{r,l}) (k : L.Idx) : Prop where
  family : SourceLaurentFamily.{r} L.C L.hα (offComponents L.ψ {k}) (L.ψ k) (L.d k) (L.W k)
  density : ∀ a, ∃ (dt : Measure (L.I k → Circle)) (_ : dt.IsHaarMeasure) (_ : dt.InnerRegular),
    ∀ q : sourceCentralFibre L.C a, ∃ z : centralPoints L.X.G, sourceHeightClass L.C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥L.C.compactTests) (sourceWindow L.C L.hα a L.ψ {k})
        dt Torus.unitaryPoint (sourceFreeTransform L.C L.hα a (offComponents L.ψ {k}) (L.ψ k))
        (sourceOrbitForm L.C L.meas L.b z j) ρ

theorem Densities.expansion {L : SourceFactor.{r,l}} {k : L.Idx} (h : L.Densities k) :
    L.Expansion k := by
  intro a
  obtain ⟨dt, _, _, hd⟩ := h.density a
  exact h.family.orbitalSpectrum L.H L.induced a hd

end SourceFactor

namespace DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {K : Type} [Field K] [NumberField K] {Idx : Type u} {A : Diagram.{w,u} K Idx}
  (P : Parameters.{w,u,z} A) {i : Idx}

/-- Compatibility of a variation of one factor with descent on the full
compact test space. Only its restriction to the specified part is compared. -/
def FactorDescent (L : SourceFactor.{r,l}) (k : L.Idx) (ν : P.Ω i) (t : ℝ)
    (g : L.Test → (A.site i).Test) : Prop :=
  ∀ a : L.Height, ∃ (Good : ∀ j, (P.Ω j → P.Ω i) → ℝ → (L.C.compactTests → (A.site j).Test) → Prop)
    (u : L.C.compactTests → (A.site i).Test),
    P.SourceDescent L.C L.hα (offComponents L.ψ {k}) (L.ψ k) ν Good ∧ Good i id t u ∧
    ∀ x : sourcePart L.C L.hα L.ψ L.s a {k}, g x.val = u x.val.val

variable {P} {ν : P.Ω i} {t : ℝ}

theorem sampledComponent_of_factor {L : SourceFactor.{r,l}} {k : L.Idx} (hk : k ∈ L.s)
    (h : L.Densities k) {S : Type*} {g : S → L.Test → (A.site i).Test}
    (hg : ∀ s, P.FactorDescent L k ν t (g s)) (a : L.Height) :
    P.SampledComponent (E := L.Test) L.D (sourcePart L.C L.hα L.ψ L.s a {k}) ν t
      (fun s x => g s x.val) := by
  let e := sourcePartEquiv L.C L.hα L.ψ L.s a (Set.singleton_subset_iff.mpr hk)
  obtain ⟨dt, _, _, hd⟩ := h.density a
  exact sampledComponent_of_source h.family a L.H L.induced hd e.toLinearMap e.surjective
    (fun _ hx => hx) (fun s => hg s a)

variable {V : Type} [DecidableEq V] {B : SourceProducts.{r,l} V}
  {E : Type} [AddCommGroup E] [Module ℂ E] {M : (A.site i).data.Level}
  {p : MultilinearMap ℂ (B.tests E) M.Tests} {Δ : Type*} {R : Δ → M.Tests →ₗ[ℂ] ℂ}

/-- One collection of local data works for all systems of orbital rows
admitting the prescribed local factorizations. -/
structure ProductDescent (P : Parameters.{w,u,z} A) (B : SourceProducts.{r,l} V)
    (p : MultilinearMap ℂ (B.tests E) M.Tests) (ν : P.Ω i) (t : ℝ) : Prop where
  densities : ∀ v, ∀ k ∈ (B.atPlace v).s ∩ (B.atPlace v).P, (B.atPlace v).Densities k
  descent : ∀ v, ∀ k ∈ (B.atPlace v).s ∩ (B.atPlace v).P, ∀ f,
    P.FactorDescent (B.atPlace v) k ν t (fun x => extend M (p.toLinearMap f (some v) x))

theorem ProductDescent.samples (d : P.ProductDescent B p ν t) (h : (B.minimal E).Supports p R) :
    P.ComponentSamples ((B.minimal E).conditions h) ν t := by
  apply componentSamples_of_factors
  rintro (_ | v) hv U hU
  · exact (hv rfl).elim
  · change U ∈ (B.atPlace v).par at hU
    obtain ⟨a, k, hk, rfl⟩ := hU
    exact sampledComponent_of_factor (g := fun f x => extend M (p.toLinearMap f (some v) x))
      hk.1 (d.densities v k hk) (d.descent v k hk) a

theorem ProductDescent.spectra (d : P.ProductDescent B p ν t) (h : (B.minimal E).Supports p R) :
    ((B.minimal E).conditions h).Spectra (P.differenceForm i t M ν) ∧
    ∀ hq, ((B.minimal E).conditions h).Spectra (P.stableForm i hq t M ν) :=
  (d.samples h).spectra

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
