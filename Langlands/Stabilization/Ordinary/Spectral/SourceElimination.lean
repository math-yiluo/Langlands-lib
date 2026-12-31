import Langlands.Stabilization.Ordinary.Spectral.FiniteSpans
import Langlands.Stabilization.Ordinary.Spectral.SourceProductSpectra

/-! # Elimination on products of supported source tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscreteCoverage DiscreteDomain DiscretePowers Multiplier TestRestrictions

attribute [local instance] sourceSupportedGroup
universe w u z r l
variable {F : Type} [Field F] [NumberField F]
  {V : Type} [DecidableEq V] {B : SourceProducts.{r,l} V}
  {E : Type} [AddCommGroup E] [Module ℂ E]

namespace SourceProducts

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {M : D.Level}
  {N : Model M} {p : MultilinearMap ℂ (B.tests E) M.Tests}

/-- The regular stable kernel description and a factorization of the
lifted global orbital integrals against the local rational rows. -/
def Fibres (B : SourceProducts.{r,l} V) (N : Model M)
    (p : MultilinearMap ℂ (B.tests E) M.Tests) : Prop :=
  N.basis.stablyNull = N.basis.regularStableKernel ∧
  ∃ (Q : N.basis.RegularNormalization) (s : ∀ v, (B.atPlace v).Stable),
    ∀ v a, Model.OrbitalFibres Q p (some v) ((s v).rows a) ((B.atPlace v).window a)

theorem Fibres.supports (h : B.Fibres N p) : (B.minimal E).Supports p N.stableRow := by
  obtain ⟨Q, s, hs⟩ := h.2
  exact (B.minimal E).supports_stable (B.lifted E s Q p hs)

end SourceProducts

namespace DiscreteInduction.Diagram.Parameters.ProductDescent

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,z} A}
  {i : ι} {L M : (A.site i).data.Level} {t : ℝ} {ν : P.Ω i}
  {p : MultilinearMap ℂ (B.tests E) M.Tests} [Fintype V]
  (d : P.ProductDescent B p ν t)

include d

/-- The difference has no orbital kernel restriction. -/
theorem difference (h : ∀ g ∈ (B.minimal E).restricted p ⊤, P.differenceSliceAt i t M g ν = 0) :
    Submodule.span ℂ (Set.range p) ≤ LinearMap.ker (P.differenceForm i t M ν) := by
  have hs := (B.minimal E).supports_empty p
  have he : (⊤ : Submodule ℂ M.Tests) = ⨅ _ : Empty, LinearMap.ker (0 : M.Tests →ₗ[ℂ] ℂ) := by
    simp
  simpa only [inf_top_eq] using (B.minimal E).eliminate hs he (d.spectra hs).1 h

/-- Intersect the product span with the global unstable space. No
hypothesis that each summand is unstable is used. -/
theorem stable (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    {N : Model M} (hf : B.Fibres N p)
    (h : ∀ g ∈ (B.minimal E).restricted p N.unstable, P.stableSliceAt i hq t M g ν = 0) :
    Submodule.span ℂ (Set.range p) ⊓ N.unstable ≤ LinearMap.ker (P.stableForm i hq t M ν) :=
  (B.minimal E).eliminate hf.supports (N.unstable_eq_rows hf.1) ((d.spectra hf.supports).2 hq) h

variable {Y W : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [Group W]
  {ρ : W →* Y ≃ₗᵢ[ℝ] Y} [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [Fintype W] (Z : Representatives ρ (P.Ω i))

omit d in
private theorem finiteProduct {Δ : Type} {R : Δ → M.Tests →ₗ[ℂ] ℂ}
    {U : Submodule ℂ M.Tests} {D : ℝ → M.Tests → ℂ} {S : M.Tests →ₗ[ℂ] ℂ}
    (hs : (B.minimal E).Supports p R) (hl : ((B.minimal E).conditions hs).Spectra S)
    (ha : ∀ g ∈ (B.minimal E).restricted p U, FiniteTransportAt Z M D g)
    {g : M.Tests} (hg : g ∈ Submodule.span ℂ (Set.range p)) (hu : g ∈ U) :
    FiniteProductAt.{w,u,z,0,0} P i M R U D S g := by
  refine ⟨Y, W, Option V, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ρ, Z, inferInstance, inferInstance, B.tests E,
    inferInstance, inferInstance, p, fun _ => True, (B.minimal E).conditions hs, ?_, hu, hl, ?_⟩
  · simpa [products] using hg
  · rw [(B.minimal E).restricted_eq hs]
    exact ha

/-- A generator for the comparison on the original level can be tested
on a larger level, allowing the auxiliary finite place to vary. -/
theorem mem_differenceSpan (e : Refines L M)
    (ha : ∀ g ∈ (B.minimal E).restricted p ⊤, FiniteTransportAt Z M (fun s => A.differenceAt i s M) g)
    {f : L.Tests} (hf : e.enlarge f ∈ Submodule.span ℂ (Set.range p)) :
    f ∈ differenceSpan.{w,u,z,0} P i t L ν := by
  have hs := (B.minimal E).supports_empty p
  exact Submodule.subset_span ⟨M, e, finiteProduct Z hs (d.spectra hs).1 ha hf Submodule.mem_top⟩

theorem mem_stableSpan (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (e : Refines L M) {N : Model M} (hN : B.Fibres N p)
    (ha : ∀ g ∈ (B.minimal E).restricted p N.unstable,
      FiniteTransportAt Z M (fun s => A.stableAt i hq s M) g)
    {f : L.Tests} (hf : e.enlarge f ∈ Submodule.span ℂ (Set.range p)) (hu : e.enlarge f ∈ N.unstable) :
    f ∈ stableSpan.{w,u,z,0} P i hq t L ν :=
  Submodule.subset_span ⟨M, e, N, hN.1, finiteProduct Z hN.supports ((d.spectra hN.supports).2 hq)
    ha hf hu⟩

end DiscreteInduction.Diagram.Parameters.ProductDescent
end Langlands.Stabilization.Ordinary.Spectral
