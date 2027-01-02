import Langlands.Stabilization.Geometric.StableTwoPlace
import Langlands.Stabilization.Geometric.OrbitalTraceValues
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # Evaluation of the stable trace on measured Levi classes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u v w r
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests GeometricRange

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    {P : HaarFamily W V} (l : GlobalLeviEmbedding M G) (s : Finset V)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)
    (L : ∀ i, Submodule ℂ (P.fibreTests K frame hζ i).Q)

/-- Evaluation at every member of the given stable basis after height restriction. -/
def leviVector (hw : P.OnLifts N) : P.LeviQ K frame hζ l s →ₗ[ℂ] (↥B.Δ → ℂ) :=
  LinearMap.pi fun δ => leviForm N δ frame hζ l s hp c hw

theorem leviVector_mk (x : P.LeviQ K frame hζ l s)
    (g : (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space)
    (hg : B.stablyNull.mkQ g = restrictLevi frame hζ l s hp c N hw x) (δ : ↥B.Δ) :
    B.endoscopic δ.val g = leviVector frame hζ l s hp c N hw x δ :=
  congrArg (stableForm δ) hg

theorem leviVector_represent (x : P.LeviQ K frame hζ l s)
    (hx : x ∈ P.cuspidalLevi K frame hζ l s hp c N L hw) :
    ∃ g ∈ TraceProducts.cuspidal (P.cuspProducts K frame hζ l s hp c L hV),
      ∀ δ : ↥B.Δ, B.endoscopic δ.val g = leviVector frame hζ l s hp c N hw x δ := by
  obtain ⟨g,hg,eg⟩ := hx
  exact ⟨g,hg,leviVector_mk frame hζ l s hp c N hw x g eg⟩

variable (A : CoefficientFamilies.{u,v,w,r} B) {I : Type*}
    (Y : TraceExpansion (F := F) ⟨M,W,ζ,V,hecke ζ V hV ((centralHeight W).2.2.2 V) K,B,A⟩ I)
    (h : M.toMultipleGroup.IsQuasiSplit) (hy : Y.StableInput h)
    (hL : TraceProducts.cuspidal (P.cuspProducts K frame hζ l s hp c L hV) ≤
      TraceProducts.cuspidal Y.tests)

/-- The linear extension on the full quotient, evaluated below on the cuspidal subspace. -/
def leviTrace (hw : P.OnLifts N) : P.LeviQ K frame hζ l s →ₗ[ℂ] ℂ :=
  (Y.hatStable h).comp (leviVector frame hζ l s hp c N hw)

include hy hL in
theorem leviTrace_apply (x : P.LeviQ K frame hζ l s)
    (hx : x ∈ P.cuspidalLevi K frame hζ l s hp c N L hw) :
    leviTrace frame hζ l s hp c N A Y h hw x =
      ∑ᶠ δ : ↥B.Δ, A.stable orbital h δ * leviForm N δ frame hζ l s hp c hw x := by
  obtain ⟨g,hg,eg⟩ := leviVector_represent frame hζ l s hp c N hw L x hx
  exact Y.hatStable_apply geometricExpansion h hy (leviVector frame hζ l s hp c N hw x)
    ⟨g,hL hg,eg⟩

include hy in
theorem leviTrace_representative (x : P.LeviQ K frame hζ l s)
    (g : (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space)
    (hc : g ∈ TraceProducts.cuspidal Y.tests)
    (hg : B.stablyNull.mkQ g = restrictLevi frame hζ l s hp c N hw x) :
    leviTrace frame hζ l s hp c N A Y h hw x = Y.trace.residual h g := by
  have e := leviVector_mk frame hζ l s hp c N hw x g hg
  unfold leviTrace
  rw [LinearMap.comp_apply,Y.hatStable_apply geometricExpansion h hy _ ⟨g,hc,e⟩]
  obtain ⟨he,hl,hsp,hcov,hg',hr⟩ := hy
  rw [GeometricTrace.residual_cuspidal Y.terms Y.trace g Y.tests Y.roots Y.space
    geometricExpansion Y.support hc h (he g) hl hsp hcov hg' hr]
  exact finsum_congr fun δ => congrArg (A.stable orbital h δ * ·) (e δ).symm

end Langlands.Stabilization.Geometric.HaarFamily
