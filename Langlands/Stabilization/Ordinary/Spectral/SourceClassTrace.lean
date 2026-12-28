import Langlands.Stabilization.Ordinary.Spectral.SourceTraceDecay

/-! # Descent of a source trace to central orbital classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {J : Type*} (O : OrbitalChart D J)

omit [IsTopologicalGroup G] in
theorem realHeightTwist_kernel (l : B →+ ℝ) (f : SchwartzBruhat G) (hf : f ∈ O.compact.kernel) :
    realHeightTwist D l f ∈ O.compact.kernel := by
  let b := fun y : B => (Real.exp (l (y - D.origin)) : ℂ)
  have h : realHeightTwist D l f = D.compactCut b f := by
    apply Subtype.ext
    funext g
    change (Real.exp (l (D.linear (Additive.ofMul g))) : ℂ) * f g = b (D.height g) * f g
    simp only [b, HeightChart.height, add_sub_cancel_left]
  rw [Tests.kernel, Submodule.mem_iInf] at hf ⊢
  intro i
  change O.value i (realHeightTwist D l f) = 0
  rw [h, O.atHeight, show O.value i f = 0 from hf i, mul_zero]

theorem kernel_le_of_expansion_mod (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))
    (X : Submodule ℂ (SchwartzBruhat G)) (hX : O.compact.kernel ≤ X)
    {U : Distribution G} (h : U ∈ Submodule.span ℂ (twistedForms O temp) ⊔ X.dualAnnihilator) :
    O.compact.kernel ≤ LinearMap.ker U := by
  have hle : Submodule.span ℂ (twistedForms O temp) ⊔ X.dualAnnihilator ≤
      O.compact.kernel.dualAnnihilator := by
    refine sup_le (Submodule.span_le.mpr ?_) (fun T hT => (Submodule.mem_dualAnnihilator T).mpr
      fun f hf => (Submodule.mem_dualAnnihilator T).mp hT f (hX hf))
    rintro _ ⟨T, _, _, _, _, l, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    have hz : O.compact.classOf (realHeightTwist D l f) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (realHeightTwist_kernel O l f hf)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero]
  exact fun f hf => (Submodule.mem_dualAnnihilator U).mp (hle h) f hf

end Compact

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (hα : M.α = Iso.refl M.G)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (rationalPoints M.G) W)
  (hπ : IsAdmissible π) {Z : Subgroup (rationalPoints M.G)} {ζ : Z →* Circle}

theorem sourceTrace_kernel (temp : Set (M.tests.Q →ₗ[ℂ] ℂ))
    (hexp : Character.distribution M.D.dg π hπ ∈
      Submodule.span ℂ (twistedForms (ordinarySourceChart M hα) temp) ⊔
        (sourceCuspidalTests M).dualAnnihilator) :
    M.tests.kernel ≤ LinearMap.ker (Character.distribution M.D.dg π hπ) := by
  refine kernel_le_of_expansion_mod (ordinarySourceChart M hα) temp (sourceCuspidalTests M) ?_ hexp
  intro f hf
  rw [Tests.kernel, Submodule.mem_iInf] at hf
  exact mem_sourceCuspidalTests.mpr fun j p => hf (j.2.val.L.ambient p)

variable (hk : M.tests.kernel ≤ LinearMap.ker (Character.distribution M.D.dg π hπ))

/-- The character applied to the compact components of a central class
at one valuation height over each quotient coordinate. -/
def sourceClassTrace : (centralTests (ordinarySourceChart M hα) Z ζ).Q →ₗ[ℂ]
    (sourceQuotient M Z → ℂ) :=
  centralClassCoefficient (ordinarySourceChart M hα) Quotient.out
    (M.tests.kernel.liftQ (Character.distribution M.D.dg π hπ) hk)

theorem sourceClassTrace_mk (φ : centralAc (ordinaryChart M.D.reductive) Z ζ) :
    sourceClassTrace hα π hπ hk ((centralTests (ordinarySourceChart M hα) Z ζ).classOf φ) =
      sourceTrace π hπ φ := rfl

theorem sourceClassTrace_slice (hζ : ∀ (z : Z) (w : W), π z.val w = (ζ z : ℂ) • w)
    (x : (centralTests (ordinarySourceChart M hα) Z ζ).Q)
    (φ : centralAc (ordinaryChart M.D.reductive) Z ζ)
    (hφ : (centralTests (ordinarySourceChart M hα) Z ζ).classOf φ = x)
    (l : valuationLattice M.G) :
    sourceClassTrace hα π hπ hk x (QuotientAddGroup.mk l) =
      Character.distribution M.D.dg π hπ ((ordinaryChart M.D.reductive).slice l φ.val) := by
  rw [← hφ, sourceClassTrace_mk, sourceTrace_mk π hπ hζ]

end Langlands.Stabilization.Ordinary.Spectral
