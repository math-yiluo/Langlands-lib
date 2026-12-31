import Langlands.Stabilization.Ordinary.Spectral.SourceTensorCoverage
import Langlands.Stabilization.Ordinary.Spectral.SourceElimination

/-! # Cofinal tensor criteria for the comparison spans -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscreteCoverage DiscreteDomain DiscretePowers Multiplier TestRestrictions
open SourceProducts RealizedLevels RealizedLevels.Discrete
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w u z r l
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,z} A} {i : ι} {L : (A.site i).data.Level}
  {V : Finset (Place F)} {ν : P.Ω i} {t : ℝ}

/-- Local realization and descent data at a compatible refinement. The
finite set `V` specifies where all the local tests must lift. -/
structure TensorRefinement (P : Parameters.{w,u,z} A) (L : (A.site i).data.Level)
    (V : Finset (Place F)) (ν : P.Ω i) (t : ℝ) where
  M : (A.site i).data.Level
  refines : Refines L M
  places : V ⊆ M.V
  compat : CompatibleLevel (A.site i).levels M
  fit : (coordinates (A.site i).levels (A.site i).data.ζ).Fits M M.V
  B : SourceProducts.{r,l} ↥M.finite
  maps : B.TensorMaps ((A.site i).levels.tests (A.site i).data.ζ)
  covers : maps.Covers V
  descent : P.ProductDescent B (maps.product fit) ν t

namespace TensorRefinement

variable (Q : P.TensorRefinement.{w,u,z,r,l} L V ν t)

/-- The separation inputs are needed only on the restricted space. -/
def Transport (U : Submodule ℂ Q.M.Tests) (K : ℝ → Q.M.Tests → ℂ) : Prop :=
  ∃ (Y W : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : Group W)
    (_ : FiniteDimensional ℝ Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : Fintype W)
    (ρ : W →* Y ≃ₗᵢ[ℝ] Y) (Z : Representatives ρ (P.Ω i)),
    ∀ g ∈ (Q.B.minimal (((A.site i).levels.tests (A.site i).data.ζ).Local none)).restricted
      (Q.maps.product Q.fit) U, FiniteTransportAt Z Q.M K g

end TensorRefinement

namespace Radii

variable (R : P.Radii)

/-- For each label on the radius, the refinement may depend on the set
of places in which arbitrary local factors are requested. -/
def DifferenceTensors (t : ℝ) (L : (A.site i).data.Level) : Prop :=
  ∀ ν, R.height i ν = t → ∃ E, TensorLevels (A.site i).data (A.site i).levels E ∧
    ∀ V, E ∪ L.V ⊆ V → ∃ Q : P.TensorRefinement.{w,u,z,r,l} L V ν t,
      Q.Transport ⊤ (fun s => A.differenceAt i s Q.M)

/-- On the stable side require factorization of the orbital fibres and
compatibility of regular stable rows under enlargement. -/
def StableTensors (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) (N : Model L) : Prop :=
  N.basis.stablyNull = N.basis.regularStableKernel ∧
  ∀ ν, R.height i ν = t → ∃ E, TensorLevels (A.site i).data (A.site i).levels E ∧
    ∀ V, E ∪ L.V ⊆ V → ∃ (Q : P.TensorRefinement.{w,u,z,r,l} L V ν t) (N' : Model Q.M),
      N.ExtendsRows N' Q.refines ∧ Q.B.Fibres N' (Q.maps.product Q.fit) ∧
        Q.Transport N'.unstable (fun s => A.stableAt i hq s Q.M)

variable {R} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit} {N : Model L}

theorem DifferenceTensors.span_eq_top (h : R.DifferenceTensors.{w,u,z,r,l} t L)
    (hν : R.height i ν = t) : P.differenceSpan.{w,u,z,0} i t L ν = ⊤ := by
  obtain ⟨E, H, hh⟩ := h ν hν
  refine eq_top_iff.mpr fun f _ => ?_
  obtain ⟨V, hv, hf⟩ := H.coverage.{w,r,l} L (fun _ : Unit => f)
  obtain ⟨Q, Y, W, _, _, _, _, _, _, _, ρ, Z, hz⟩ := hh V hv
  exact Q.descent.mem_differenceSpan Z Q.refines hz
    (hf Q.M Q.refines Q.fit Q.places Q.compat Q.maps Q.covers ())

theorem StableTensors.spans (h : R.StableTensors.{w,u,z,r,l} hq t N) :
    R.SpansUnstable.{w,u,z,0} hq t N := by
  intro ν hν f hu
  obtain ⟨E, H, hh⟩ := h.2 ν hν
  obtain ⟨V, hv, hf⟩ := H.coverage.{w,r,l} L (fun _ : Unit => f)
  obtain ⟨Q, N', he, hb, Y, W, _, _, _, _, _, _, _, ρ, Z, hz⟩ := hh V hv
  exact Q.descent.mem_stableSpan Z hq Q.refines hb hz
    (hf Q.M Q.refines Q.fit Q.places Q.compat Q.maps Q.covers ()) (he.unstable h.1 hb.1 hu)

end Radii
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
