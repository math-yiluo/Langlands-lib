import Langlands.Stabilization.Ordinary.Spectral.SourceFixedSpans
import Langlands.Stabilization.Ordinary.Spectral.SourceJointProducts

/-! # Stable spectral slices from measured source products at a refinement -/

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
open GeometricTests Langlands.Endoscopy.SimultaneousTransfer TestRestrictions
set_option backward.isDefEq.respectTransparency false

namespace SourceProducts

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {M : D.Level}
  {B : SourceProducts.{r,l} ↥M.finite} {E : Type} [AddCommGroup E] [Module ℂ E]
  {N : Model M} {p : MultilinearMap ℂ (B.tests E) M.Tests}

/-- Comparison at a single discrete level using measured products
with a joint infinite factor and local stable orbital evaluations. -/
def JointComparison (B : SourceProducts.{r,l} ↥M.finite) (N : Model M)
    (p : MultilinearMap ℂ (B.tests E) M.Tests) : Prop :=
  ∃ (Q : N.basis.RegularNormalization) (P : HaarFamily D.Z M.V) (K : ArchCompact D.Z M.V)
    (frame : M.V → HaarFrame.{0}) (hζ : D.ζ.IsUnitary)
    (J : B.JointMaps E (P.measuredPlaces K frame hζ)), P.OnLifts Q ∧ J.Realizes p ∧ J.Matches

theorem JointComparison.conditions (h : B.JointComparison N p) :
    Nonempty N.basis.RegularNormalization ∧ (B.minimal E).Supports p N.stableRow := by
  obtain ⟨Q,_,_,_,_,_,hw,hj,hs⟩ := h
  exact ⟨⟨Q⟩,JointMaps.supports hj hs hw⟩

end SourceProducts

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,z} A} {i : ι}
  {L : (A.site i).data.Level} {ν : P.Ω i} {t : ℝ}
  (H : TensorLevels (A.site i).data (A.site i).levels L.V)
  (hL : CompatibleLevel (A.site i).levels L)

namespace TensorRefinement

variable (Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t)

/-- Membership at any refinement carrying the indicated comparison
and the restricted spectral transport. -/
theorem mem_stableSpan_of_joint {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit}
    {N' : Model Q.M} (hc : Q.B.JointComparison N' (Q.maps.product Q.fit))
    (ht : Q.Transport N'.unstable (fun s => A.stableAt i hq s Q.M))
    {f : L.Tests} (hf : Q.refines.enlarge f ∈ Submodule.span ℂ (Set.range (Q.maps.product Q.fit)))
    (hu : Q.refines.enlarge f ∈ N'.unstable) :
    f ∈ P.stableSpan.{w,u,z,0} i hq t L ν := by
  obtain ⟨⟨Q₀⟩,hs⟩ := hc.conditions
  obtain ⟨X,W,_,_,_,_,_,_,_,ρ,Z,hz⟩ := ht
  let E := (((A.site i).levels.tests (A.site i).data.ζ).Local none)
  refine Submodule.subset_span ⟨Q.M,Q.refines,N',Q₀.kernel,X,W,Option ↥Q.M.finite,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ρ,Z,inferInstance,inferInstance,Q.B.tests E,inferInstance,inferInstance,
    Q.maps.product Q.fit,fun _ => True,(Q.B.minimal E).conditions hs,?_,hu,
    (Q.descent.spectra hs).2 hq,?_⟩
  · simpa [products] using hf
  · rw [(Q.B.minimal E).restricted_eq hs]
    exact hz

/-- The enlarged geometric model uses unit factors outside the original
places. Its local comparisons are imposed on measured joint tests. -/
def JointEnlargement (H : TensorLevels (A.site i).data (A.site i).levels L.V)
    (Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (N : Model L) : Prop :=
  ∃ (C : CoefficientFamilies.{0,a,b,c} N.basis) (Y : (N.geometricCase C).Enlargement Q.M.V)
    (g : Y.P.tests) (_ : g.val = (LocalLabels.ofLevels (A.site i).levels (A.site i).data.ζ).units
      (Q.M.V \ L.V)) (_ : Y.RegularProducts)
    (ht : (RealizedComparison.model (A.site i).levels (A.site i).data.ζ Q.M.arch).tests.space ≤
      Y.T.space),
    let N' := Model.enlarged Y (fun f => ht (H.geometric_mem Q.M f))
    Q.B.JointComparison N' (Q.maps.product Q.fit) ∧
      Q.Transport N'.unstable (fun s => A.stableAt i hq s Q.M)

variable {H Q} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}

include hL in
theorem JointEnlargement.unstable_le
    (h : Q.JointEnlargement.{w,u,z,r,l,a,b,c} H hq N)
    (hN : N.basis.stablyNull = N.basis.regularStableKernel) :
    N.unstable ≤ P.stableSpan.{w,u,z,0} i hq t L ν := by
  obtain ⟨C, Y, g, hu, hprod, ht, hf, hz⟩ := h
  obtain ⟨hnorm⟩ := hf.conditions.1
  have he := (H.spherical hL Q.refines).extendsRows (Y := Y) (g := g)
    (hm := fun f => ht (H.geometric_mem Q.M f)) hu hprod hnorm
  exact fun f hu' => Q.mem_stableSpan_of_joint hf hz
    (H.enlarge_mem hL Q.refines Q.fit Q.covers f) (he.unstable hN hnorm.kernel hu')

end TensorRefinement

namespace Radii

variable {H} {R : P.Radii} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}

include hL in
theorem spansUnstable_of_joint (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (h : ∀ ν, R.height i ν = t → ∃ Q : P.TensorRefinement.{w,u,z,r,l} L L.V ν t,
      Q.JointEnlargement.{w,u,z,r,l,a,b,c} H hq N) :
    R.SpansUnstable.{w,u,z,0} hq t N := by
  intro ν hν
  obtain ⟨Q, hQ⟩ := h ν hν
  exact hQ.unstable_le hL hN

end Radii
end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
