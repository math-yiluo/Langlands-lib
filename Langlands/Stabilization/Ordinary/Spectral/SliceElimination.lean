import Langlands.Stabilization.Ordinary.Spectral.OrbitalComparison
import Langlands.Stabilization.Ordinary.Spectral.RowElimination
import Langlands.Stabilization.Ordinary.Spectral.RecursiveSeparation
import Langlands.Stabilization.Ordinary.Spectral.DiscreteOrbital

/-! # From restricted separation to elimination on discrete comparisons -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

open MeasureTheory
open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions

section Fourier

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Orbital densities and a finite discrete evaluation on a fixed central
slice. The spectral image need only be closed under invariant multipliers
from the indicated algebra. -/
def LocalSpectrum (D A : Submodule ℂ E) (L : E →ₗ[ℂ] ℂ) : Prop :=
  ∃ (X T W I R : Type) (_ : Group T) (_ : TopologicalSpace T) (_ : IsTopologicalGroup T)
    (_ : LocallyCompactSpace T) (_ : PreconnectedSpace T) (_ : MeasurableSpace T)
    (_ : BorelSpace T) (μ : Measure T) (_ : μ.IsHaarMeasure) (_ : μ.InnerRegular)
    (_ : Group W) (_ : Fintype W) (_ : MulAction W X) (_ : Fintype I) (_ : Fintype R)
    (J : I → A →ₗ[ℂ] ℂ) (e : T → X) (φ : A → X → ℂ) (ρ : I → T → ℂ)
    (a : R → X) (c : R → ℂ) (χ : X → ℂ) (B : Subalgebra ℂ (X → ℂ)),
    (∀ f : A, (∀ i, J i f = 0) → (f : E) ∈ D) ∧
    (∀ i, FourierDensity μ e φ (J i) (ρ i)) ∧
    (∀ f : A, L f = ∑ r, c r * φ f (a r)) ∧ Torus.AffineCharacters W χ e ∧
    (∀ w : W, (fun x => χ (w • x)) ∈ B) ∧ (∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ B) ∧
    ∀ f, ∀ q ∈ B, (∀ (w : W) x, q (w • x) = q x) → ∃ g, φ g = φ f * q

theorem LocalSpectrum.remove {D A : Submodule ℂ E} {L : E →ₗ[ℂ] ℂ}
    (h : LocalSpectrum D A L) (h0 : A ⊓ D ≤ LinearMap.ker L) : A ≤ LinearMap.ker L := by
  obtain ⟨X, T, W, I, R, _, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, J, e, φ, ρ,
    a, c, χ, B, hj, horb, hdisc, ha, hχ, hi, hm⟩ := h
  have hz := vanishes_on_slice (L := L.comp A.subtype) horb a c hdisc W χ B ha hχ hi hm
    (fun f hf => LinearMap.mem_ker.mp (h0 ⟨f.property, hj f hf⟩))
  exact fun f hf => LinearMap.mem_ker.mpr (hz ⟨f, hf⟩)

end Fourier

variable {B : Type*} [DecidableEq B] {H : B → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}

/-- An enlarged level with one intact block, an auxiliary finite place, and
local decompositions preserving a given family of orbital rows. -/
structure ProductConditions (p : MultilinearMap ℂ H T) (P : (∀ v, H v) → Prop)
    (R : Δ → T →ₗ[ℂ] ℂ) where
  b : B
  a : B
  ne : a ≠ b
  S : Set B
  F : Set B
  aux : a ∈ F
  away : b ∉ S
  C : ∀ v, Submodule ℂ (H v)
  K : ∀ v, Submodule ℂ (H v)
  D : ∀ v, Submodule ℂ (H v)
  J : ∀ v, Submodule ℂ (H v)
  par : ∀ v, Set (Submodule ℂ (H v))
  two : products p P ≤ twoPlace p C
  strong : ∀ v, v ≠ b → D v ≤ J v
  atAux : J a ≤ D a
  weak : ∀ v ∈ S, J v ≤ K v
  split : ∀ v, v ≠ b → LocalExpansion p P R v (J v) (par v)

namespace ProductConditions

variable {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {R : Δ → T →ₗ[ℂ] ℂ}
  (Q : ProductConditions p P R)

def restricted (U : Submodule ℂ T) : Submodule ℂ T :=
  globalDoubleZero p (twoPlaceZero p Q.C Q.S Q.K ⊓ U) Q.F Q.D

/-- The members of `par v` can already be restricted to individual heights. -/
def Spectra (L : T →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, v ≠ Q.b → ∀ u ∈ Submodule.span ℂ (Set.range fun f => p.toLinearMap f v),
    ∀ A ∈ Q.par v, LocalSpectrum (Q.D v) A (L.comp u)

theorem eliminate [Fintype B] {U : Submodule ℂ T} (hU : U = ⨅ δ, LinearMap.ker (R δ))
    {L : T →ₗ[ℂ] ℂ} (h : Q.Spectra L) (h0 : ∀ f ∈ Q.restricted U, L f = 0) :
    products p P ⊓ U ≤ LinearMap.ker L := by
  subst U
  refine eliminate_doubleZero Q.b Q.a Q.ne Q.aux Q.away Q.two Q.strong Q.atAux Q.weak Q.split
    ?_ (fun f hf => LinearMap.mem_ker.mpr (h0 f hf))
  intro v hv u hu A ha hker
  exact (h v hv u hu A ha).remove hker

end ProductConditions

universe w u z
variable {F : Type} [Field F] [NumberField F]

namespace DiscreteDomain.Model

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {M : D.Level} (N : Model M)

def stableRow (δ : D.ζ.RegularStableClass M.V) : M.Tests →ₗ[ℂ] ℂ :=
  (N.basis.regularStableSum δ).comp N.realize

theorem unstable_eq_rows (h : N.basis.stablyNull = N.basis.regularStableKernel) :
    N.unstable = ⨅ δ, LinearMap.ker (N.stableRow δ) := by
  ext f
  rw [N.mem_unstable h]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, stableRow, LinearMap.comp_apply]

end DiscreteDomain.Model

namespace DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,z} A)
  {i : ι} {M : (A.site i).data.Level} {τ : ℝ}

def differenceForm (i : ι) (t : ℝ) (M : (A.site i).data.Level) (ω : P.Ω i) : M.Tests →ₗ[ℂ] ℂ :=
  (P.endoscopicSlice i id ω t - P.traceSlice i id ω t).comp (extend M)

def stableForm (i : ι) (_hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (M : (A.site i).data.Level) (ω : P.Ω i) : M.Tests →ₗ[ℂ] ℂ :=
  (P.residualSlice i id ω t).comp (extend M)

variable {P} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ (P.Ω i))

/-- The support radius, action on the particular input, and constants of
the multiplier estimate may all depend on the original restricted test. -/
def SeparationAt (M : (A.site i).data.Level) (τ : ℝ) (L : ℝ → M.Tests → ℂ) (f : M.Tests) : Prop :=
  ∃ (size : ∀ j, P.Ω j → ℝ) (r k : ℝ) (u : (V → ℂ) → M.Tests),
    0 ≤ r ∧ 0 < k ∧ P.Supported size i r (extend M f) ∧
    (∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ) ∧ ActsOn Z M f u ∧
    LeviEstimate ρ r k τ (fun t g => L t (u g))

variable [Fintype W] [Fintype B] (R : P.Radii) {p : MultilinearMap ℂ H M.Tests}
  {allowed : (∀ v, H v) → Prop}

theorem difference_on_products (Q : ProductConditions p allowed (fun _ : Empty => 0))
    (hsep : ∀ f ∈ Q.restricted ⊤, SeparationAt Z M τ (fun t => A.differenceAt i t M) f)
    (ω : P.Ω i) (hω : R.height i ω = τ) (hloc : Q.Spectra (P.differenceForm i τ M ω))
    (f : M.Tests) (hf : f ∈ products p allowed) : P.differenceSliceAt i τ M f ω = 0 := by
  have he : (⊤ : Submodule ℂ M.Tests) = ⨅ _ : Empty, LinearMap.ker (0 : M.Tests →ₗ[ℂ] ℂ) := by
    simp
  refine LinearMap.mem_ker.mp (Q.eliminate he hloc ?_ (show f ∈ products p allowed ⊓ ⊤ from
    ⟨hf, Submodule.mem_top⟩))
  intro g hg
  obtain ⟨_, _, _, _, hr, hk, hs, hz, hu, he⟩ := hsep g hg
  exact differenceSliceAt_zero R Z hr hk hs hz hu he ω hω

theorem stable_on_products (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (N : DiscreteDomain.Model M) (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (Q : ProductConditions p allowed N.stableRow)
    (hsep : ∀ f ∈ Q.restricted N.unstable, SeparationAt Z M τ (fun t => A.stableAt i hq t M) f)
    (ω : P.Ω i) (hω : R.height i ω = τ) (hloc : Q.Spectra (P.stableForm i hq τ M ω))
    (f : M.Tests) (hf : f ∈ products p allowed) (hu : f ∈ N.unstable) :
    P.stableSliceAt i hq τ M f ω = 0 := by
  refine LinearMap.mem_ker.mp (Q.eliminate (N.unstable_eq_rows hN) hloc ?_ (show
    f ∈ products p allowed ⊓ N.unstable from ⟨hf, hu⟩))
  intro g hg
  obtain ⟨_, _, _, _, hr, hk, hs, hz, ha, he⟩ := hsep g hg
  exact stableSliceAt_zero R Z hq hr hk hs hz ha he ω hω

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
