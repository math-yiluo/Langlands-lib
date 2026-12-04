import Langlands.Geometry.Analytic.SchemeAnalytificationAffinoidPoints
import Langlands.Geometry.Analytic.SchemeAnalytificationOpenGluing
import Langlands.Geometry.Analytic.SeparatedAnalytificationDensity
import Langlands.Geometry.Analytic.Spectrum.ResidueField.Definitions

/-! # Analytic points given by extension-field-valued scheme points -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Analytic.SchemeAnalytification

open CategoryTheory _root_.AlgebraicGeometry Topology
open AffinoidPoints AffineSchemeAnalytification AffineAnalytification
open SeparatedAnalytificationDensity (normComp normComp_apply)

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
  {L : Type u} [NormedField L] [NormedAlgebra K L]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem normComp_extendsNorm {A : Type u} [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] L) : ExtendsNorm K (normComp φ.toRingHom) := by
  intro c
  change ‖φ (algebraMap K A c)‖ = ‖c‖
  rw [AlgHom.commutes, norm_algebraMap' L]

/-- The point on an affine chart whose coordinate seminorm is `a ↦ ‖φ a‖`. -/
def chartExtensionPoint (U : X.affineOpens) (φ : CoordinateRing (structureMap f U) →ₐ[K] L) :
    LocalSpace K f U :=
  ImmersionComparison.pointOfSeminorm K (chartPresentation K f U) (normComp φ.toRingHom)
    (normComp_extendsNorm K φ)

@[simp]
theorem pointSeminorm_chartExtensionPoint (U : X.affineOpens)
    (φ : CoordinateRing (structureMap f U) →ₐ[K] L) (a : CoordinateRing (structureMap f U)) :
    pointSeminorm K (chartPresentation K f U) (chartExtensionPoint K f U φ) a = ‖φ a‖ := by
  simp only [chartExtensionPoint, ImmersionComparison.pointSeminorm_pointOfSeminorm, normComp_apply]
  rfl

/-- Restricting the coordinate functions along an affine open inclusion produces the same
point after inclusion into the larger chart. -/
theorem chartExtensionPoint_restriction {U V : X.affineOpens} (h : (V : X.Opens) ≤ U)
    (φ : CoordinateRing (structureMap f V) →ₐ[K] L) :
    localMap K f h (chartExtensionPoint K f V φ) =
      chartExtensionPoint K f U (φ.comp (restriction f h)) := by
  apply SeminormComparison.pointSeminorm_injective K (chartPresentation K f U)
  apply MulRingSeminorm.ext
  intro a
  change pointSeminorm K (chartPresentation K f U)
    (baseMap K (chartPresentation K f U) (chartPresentation K f V) (restriction f h)
      (chartExtensionPoint K f V φ)) a = _
  simp only [pointSeminorm_baseMap, pointSeminorm_chartExtensionPoint, AlgHom.comp_apply]

/-- Affine presentations of the same extension-field-valued scheme point give the same
point of the glued analytification. -/
theorem ι_chartExtensionPoint_eq (U V : X.affineOpens)
    (φ : CoordinateRing (structureMap f U) →ₐ[K] L)
    (ψ : CoordinateRing (structureMap f V) →ₐ[K] L)
    (e : schemePoint U φ = schemePoint V ψ) :
    ι K f U (chartExtensionPoint K f U φ) = ι K f V (chartExtensionPoint K f V ψ) := by
  let p := schemePoint U φ
  let x := p (IsLocalRing.closedPoint L)
  have hxU : x ∈ (U : X.Opens) := by
    change (U : X.Opens).ι _ ∈ (U : X.Opens)
    exact Subtype.property _
  have hxV : x ∈ (V : X.Opens) := by
    change schemePoint U φ (IsLocalRing.closedPoint L) ∈ (V : X.Opens)
    rw [e]
    change (V : X.Opens).ι _ ∈ (V : X.Opens)
    exact Subtype.property _
  obtain ⟨W, hW, hxW, hWUV⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := (U : X.Opens) ⊓ (V : X.Opens)) ⟨hxU, hxV⟩
  let W' : X.affineOpens := ⟨W, hW⟩
  have hWU : (W' : X.Opens) ≤ U := hWUV.trans inf_le_left
  have hWV : (W' : X.Opens) ≤ V := hWUV.trans inf_le_right
  have hr : Set.range p ⊆ ((W' : X.Opens) : Set X) := by
    rintro _ ⟨z, rfl⟩
    have hz : (z : PrimeSpectrum L) = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    rw [hz]
    exact hxW
  obtain ⟨γ, hγ⟩ := exists_schemePoint_eq U W' φ hr
  have hγU : γ.comp (restriction f hWU) = φ :=
    schemePoint_injective U ((schemePoint_restriction hWU γ).trans hγ)
  have hγV : γ.comp (restriction f hWV) = ψ :=
    schemePoint_injective V ((schemePoint_restriction hWV γ).trans (hγ.trans e))
  calc
    _ = ι K f W' (chartExtensionPoint K f W' γ) := by
      rw [← ι_localMap K f hWU, chartExtensionPoint_restriction, hγU]
    _ = _ := by
      rw [← ι_localMap K f hWV, chartExtensionPoint_restriction, hγV]

/-- Every point on an affine chart is realized by evaluation in a normed extension field,
using a residue fraction field of a bounded affinoid chart containing it. -/
theorem exists_chartExtensionPoint (U : X.affineOpens) (x : LocalSpace K f U) :
    ∃ (L : Type u) (nL : NormedField L), letI := nL
      ∃ (aL : NormedAlgebra K L), letI := aL
        ∃ φ : CoordinateRing (structureMap f U) →ₐ[K] L, x = chartExtensionPoint K f U φ := by
  let P := chartPresentation K f U
  obtain ⟨m, s, rfl⟩ := AffineAnalytification.exists_chart K P x
  let L := BanachSpectrum.NormedResidueField K s
  let ψ : algebra K P m →ₐ[K] L :=
    { toRingHom := BanachSpectrum.residueFieldMap K s
      commutes' := fun _ => rfl }
  let φ := ψ.comp (PolynomialLocus.algebraMap P (AnalyticAffineSpace.polyradius K P.arity m))
  refine ⟨L, inferInstance, inferInstance, φ, ?_⟩
  apply SeminormComparison.pointSeminorm_injective K P
  apply MulRingSeminorm.ext
  intro a
  rw [pointSeminorm_chartExtensionPoint, pointSeminorm_chart, chartSeminorm_apply]
  exact (BanachSpectrum.norm_residueFieldMap K s _).symm

end Langlands.Analytic.SchemeAnalytification
