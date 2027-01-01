import Langlands.Stabilization.Ordinary.Spectral.SourceFixedLevel
import Langlands.Stabilization.Ordinary.Spectral.SourceUnitExtension
import Langlands.Stabilization.Ordinary.Spectral.SourceTensorSpans

/-! # One spherical refinement per infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open DiscreteInduction DiscreteCoverage DiscreteDomain RealizedLevels RealizedLevels.Discrete
open SourceProducts RealizedTests
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w u z r l a b c
variable {F : Type} [Field F] [NumberField F]

namespace SourceProducts.TensorLevels

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {Lv : TransferLevels G}
  {L M : D.Level} (H : TensorLevels D Lv L.V) (hL : CompatibleLevel Lv L)

include H hL

theorem spherical (e : Refines L M) : SphericalRefinement Lv L M :=
  ⟨e, hL, fun i => (hL i).of_enlarges (e.component i), fun p _ hp => H.good p hp⟩

/-- The whole enlarged image is in the span of products, even when each
new finite factor need only provide the prescribed unit. -/
theorem enlarge_mem (e : Refines L M) (h : (coordinates Lv D.ζ).Fits M M.V)
    {B : SourceProducts.{r,l} ↥M.finite} {m : B.TensorMaps (Lv.tests D.ζ)}
    (hc : m.Covers L.V) (f : L.Tests) :
    e.enlarge f ∈ Submodule.span ℂ (Set.range (m.product h)) := by
  let h₀ := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch L
  obtain ⟨x, rfl⟩ := H.atLevel_surjective L h₀ f
  have s := H.spherical hL e
  exact hc.enlarge_mem e.le e (RealizedLevels.Discrete.adelic_transition
    (enlargement F G D.Z D.ζ Lv) h₀ h e.le hL s.target s.good x)

end SourceProducts.TensorLevels

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,z} A} {i : ι}
  {L : (A.site i).data.Level} {ν : P.Ω i} {t : ℝ}
  (H : TensorLevels (A.site i).data (A.site i).levels L.V)
  (hL : CompatibleLevel (A.site i).levels L)

namespace TensorRefinement

variable (Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t)

include H hL in
theorem differenceSpan_eq_top (h : Q.Transport ⊤ (fun s => A.differenceAt i s Q.M)) :
    P.differenceSpan.{w,u,z,0} i t L ν = ⊤ := by
  obtain ⟨Y, W, _, _, _, _, _, _, _, ρ, Z, hz⟩ := h
  exact eq_top_iff.mpr fun f _ => Q.descent.mem_differenceSpan Z Q.refines hz
    (H.enlarge_mem hL Q.refines Q.fit Q.covers f)

/-- The geometric enlargement contains the realized Hecke tests. Its
orbital products use the spherical unit at the added places. -/
def StableEnlargement (H : TensorLevels (A.site i).data (A.site i).levels L.V)
    (Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (N : Model L) : Prop :=
  ∃ (C : CoefficientFamilies.{0,a,b,c} N.basis) (Y : (N.geometricCase C).Enlargement Q.M.V)
    (g : Y.P.tests) (_ : g.val = (LocalLabels.ofLevels (A.site i).levels (A.site i).data.ζ).units
      (Q.M.V \ L.V)) (_ : Y.RegularProducts)
    (ht : (RealizedComparison.model (A.site i).levels (A.site i).data.ζ Q.M.arch).tests.space ≤
      Y.T.space),
    let N' := Model.enlarged Y (fun f => ht (H.geometric_mem Q.M f))
    Q.B.Fibres N' (Q.maps.product Q.fit) ∧
      Q.Transport N'.unstable (fun s => A.stableAt i hq s Q.M)

variable {H Q} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}

include hL in
theorem StableEnlargement.unstable_le
    (h : Q.StableEnlargement.{w,u,z,r,l,a,b,c} H hq N)
    (hN : N.basis.stablyNull = N.basis.regularStableKernel) :
    N.unstable ≤ P.stableSpan.{w,u,z,0} i hq t L ν := by
  obtain ⟨C, Y, g, hu, hprod, ht, hf, X, W, _, _, _, _, _, _, _, ρ, Z, hz⟩ := h
  obtain ⟨hnorm, _⟩ := hf.2
  have he := (H.spherical hL Q.refines).extendsRows (Y := Y) (g := g)
    (hm := fun f => ht (H.geometric_mem Q.M f)) hu hprod hnorm
  exact fun f hu' => Q.descent.mem_stableSpan Z hq Q.refines hf hz
    (H.enlarge_mem hL Q.refines Q.fit Q.covers f) (he.unstable hN hf.1 hu')

end TensorRefinement

namespace Radii

variable {H} {R : P.Radii} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}

include hL in
theorem spansUnstable_of_fixed (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (h : ∀ ν, R.height i ν = t → ∃ Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t,
      Q.StableEnlargement.{w,u,z,r,l,a,b,c} H hq N) :
    R.SpansUnstable.{w,u,z,0} hq t N := by
  intro ν hν
  obtain ⟨Q, hQ⟩ := h ν hν
  exact hQ.unstable_le hL hN

end Radii
end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
