import Langlands.Stabilization.Ordinary.Spectral.CentralValuationFibres
import Langlands.Stabilization.Geometric.LocalCentralBasis
import Langlands.Stabilization.Geometric.LocalSourceTranslation
import Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity

/-! # Central unipotent forms on ordinary local source tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Geometric
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions CentralTranslation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
  (H : SourceHeight X) (hα : X.α = Iso.refl X.G)

include hα in
/-- The height of the stable parameter agrees with the group height even
at singular points of an ordinary source. -/
theorem source_parameter_height (g : rationalPoints X.G) :
    H.height (H.param.P.value g) = (twistedHeight X.α).height g := by
  have hi : GeometricallyInner X.α := by
    rw [hα]
    refine ⟨1, Iso.ext ?_⟩
    rw [CategoryTheory.Functor.mapIso_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      innerIso_one_hom]
  have hd := TransitionDensity.dense_regular X.D.reductive hi
  let D := twistedHeight X.α
  let _ : TopologicalSpace (HeightImage X.α) := ⊥
  have : DiscreteTopology (HeightImage X.α) := ⟨rfl⟩
  have hl : Continuous (fun x => D.height x) := (D.loc.comp (D.origin + ·)).continuous
  have hr : Continuous (fun x => H.height (H.param.P.value x)) :=
    (H.loc.comp_continuous H.param.P.continuous).continuous
  refine congrFun (Continuous.ext_on hd hr hl ?_) g
  intro x hx
  have hreg : x ∈ {p : rationalPoints X.G | Nonempty (RegularModel X.α p)} := interior_subset hx
  exact (H.factors ⟨x, hreg⟩).symm

include H hα in
theorem finite_source_unipotent : FiniteDimensional ℂ (sourceOver X {1}) := by
  let z : centralPoints X.G := 1
  let d := H.centre (H.centralParameter z)
  have hd : d.distributions = sourceOver X {1} :=
    congrArg (sourceOver X) (H.central_fibre hα z)
  rw [← hd, GermCentre.distributions_eq]
  let K := vanishing X.tests (regularNear X.tests d.index {d.c})
  have : FiniteDimensional ℂ (X.tests.Q ⧸ K) := d.finite
  exact K.dualQuotEquivDualAnnihilator.finiteDimensional

variable (C : SourceCentre X) (meas : ∀ z : centralPoints X.G, Measures X z)
  {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))

include H hα b in
theorem finite_unipotent_labels : Finite J := by
  have := finite_source_unipotent H hα
  let := FiniteDimensional.fintypeBasisIndex b
  infer_instance

/-- At the central point `z`, take its actual height slice and pull it back
by `z` to evaluate a distribution at the identity. -/
def sourceOrbitForm (z : centralPoints X.G) (j : J) : C.compactTests →ₗ[ℂ] ℂ :=
  (b j).val.comp ((invariantMap (meas z)).comp
    (C.sliceClass ((twistedHeight X.α).height z.val)))

theorem sourceOrbitForm_apply (z : centralPoints X.G) (j : J) (f : C.compactTests) :
    sourceOrbitForm C meas b z j f =
      (b j).val (invariantMap (meas z) (C.sliceClass ((twistedHeight X.α).height z.val) f)) := rfl

theorem sourceOrbitForm_basis (par : Set J) (z : centralPoints X.G) (j : J)
    (f : C.compactTests) :
    ((TranslatedUnipotent.ofBasis meas H hα b par).basis z j).val
      (C.sliceClass (H.height (H.centralParameter z).val) f) = sourceOrbitForm C meas b z j f := by
  rw [TranslatedUnipotent.ofBasis_apply]
  change (b j).val (invariantMap (meas z) (C.sliceClass (H.height (H.param.P.value z.val)) f)) = _
  rw [source_parameter_height H hα]
  rfl

theorem sourceOrbitForm_doubleZero (par : Set J) :
    localDoubleZero (H := ↥C.compactTests) (sourceOrbitForm C meas b) =
      C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par) := by
  ext f
  rw [mem_localDoubleZero, C.mem_doubleZeroTests _ H H.centralParameter (fun _ => rfl)]
  simp only [sourceOrbitForm_basis H hα]

theorem sourceOrbitForm_zero (par : Set J) :
    localZero (H := ↥C.compactTests) (sourceOrbitForm C meas b) par =
      C.zeroTests (TranslatedUnipotent.ofBasis meas H hα b par) := by
  ext f
  rw [localZero, mem_unipotentKernel, C.mem_zeroTests _ H H.centralParameter (fun _ => rfl)]
  simp only [sourceOrbitForm_basis H hα]
  rfl

/-- The character factor is inverse because the orbital comparison uses
pullback by multiplication by the point. -/
theorem sourceOrbitForm_period (u : C.Z) (z : centralPoints X.G) (j : J) (f : C.compactTests) :
    sourceOrbitForm C meas b (C.pointOf u * z) j f =
      (C.ζ u : ℂ)⁻¹ * sourceOrbitForm C meas b z j f := by
  rw [sourceOrbitForm_apply, ← TranslatedUnipotent.pull_mul]
  have he : invariantMap (meas (C.pointOf u))
      (C.sliceClass ((twistedHeight X.α).height (C.pointOf u * z).val) f) =
        (C.ζ u : ℂ)⁻¹ • C.sliceClass ((twistedHeight X.α).height z.val) f :=
    C.slice_translate f u z.val
  rw [he, map_smul, map_smul, smul_eq_mul]
  rfl

end Langlands.Stabilization.Ordinary.Spectral
