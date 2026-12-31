import Langlands.Stabilization.Ordinary.Spectral.SourceProductSpectra

/-! # Finite character expansions on double cosets -/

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

open CentralTranslation
universe r l

section Corners

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)
  {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- An ordinary Hecke generator, before the central projection. -/
def sourceCoset (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
    (g : rationalPoints X.G) : SchwartzBruhat (rationalPoints X.G) :=
  Character.cornerTestFunction X.D.dg K hK (HeckeAlgebra.Corner.doubleCoset K hK X.D.dg g)

theorem sourceCoset_eq_on_corner (K : OpenSubgroup (rationalPoints X.G))
    (hK : IsCompact (K : Set (rationalPoints X.G)))
    {U V : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] D}
    (h : ∀ g, U (sourceCoset X K hK g) = V (sourceCoset X K hK g))
    (f : HeckeAlgebra.Corner X.D.dg K hK) :
    U (Character.cornerTestFunction X.D.dg K hK f) =
      V (Character.cornerTestFunction X.D.dg K hK f) := by
  let p := (TestFunction.biInvariant K.toSubgroup K.toSubgroup).subtype.comp
    (HeckeAlgebra.Corner.toBiInvariant X.D.dg K hK).toLinearMap
  have he : ⊤ ≤ LinearMap.ker ((U - V).comp p) := by
    rw [← HeckeAlgebra.Corner.span_range_doubleCoset K hK X.D.dg]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h g))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he (Submodule.mem_top (x := f))))

theorem sourceCoset_ext {U V : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] D}
    (h : ∀ K hK g, U (sourceCoset X K hK g) = V (sourceCoset X K hK g)) : U = V := by
  ext1 f
  obtain ⟨K, _, hK, hf⟩ := TestFunction.commonCompactOpenBiInvariance (rationalPoints X.G) {f} ⊤
  exact sourceCoset_eq_on_corner X K hK (h K hK) ⟨f, hf f (Finset.mem_singleton_self _)⟩

/-- The list of distributions is fixed, but the coefficients may vary
from corner to corner. -/
def SourceCosetExpansion (S : Set (Distribution (rationalPoints X.G)))
    (U : Distribution (rationalPoints X.G)) : Prop :=
  ∃ T : Finset (Distribution (rationalPoints X.G)), ↑T ⊆ S ∧
    ∀ K hK, ∃ c : T → ℂ, ∀ g,
      U (sourceCoset X K hK g) = ∑ j : T, c j * j.val (sourceCoset X K hK g)

theorem sourceCosetExpansion_iff (S : Set (Distribution (rationalPoints X.G)))
    (U : Distribution (rationalPoints X.G)) :
    SourceCosetExpansion X S U ↔ U ∈ Submodule.span ℂ S := by
  constructor
  · rintro ⟨T, hT, h⟩
    let v : T → Distribution (rationalPoints X.G) := fun j => j.val
    have hs : Set.range v ⊆ S := by rintro _ ⟨j, rfl⟩; exact hT j.property
    refine Submodule.span_mono hs (mem_span_of_iInf_ker_le_ker ?_)
    intro f hf
    obtain ⟨K, _, hK, hbi⟩ := TestFunction.commonCompactOpenBiInvariance (rationalPoints X.G) {f} ⊤
    obtain ⟨c, hc⟩ := h K hK
    have he : U f = (∑ j : T, c j • v j) f := by
      refine sourceCoset_eq_on_corner X K hK (U := U) (V := ∑ j : T, c j • v j) ?_
        ⟨f, hbi f (Finset.mem_singleton_self _)⟩
      intro g
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, v] using hc g
    rw [LinearMap.mem_ker, he, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : f ∈ LinearMap.ker (v j) := (iInf_le (fun i => LinearMap.ker (v i)) j) hf
    rw [LinearMap.smul_apply, LinearMap.mem_ker.mp hj, smul_zero]
  · intro h
    obtain ⟨T, hT, hu⟩ := Submodule.mem_span_finite_of_mem_span h
    let v : T → Distribution (rationalPoints X.G) := fun j => j.val
    have hr : Set.range v = ↑T := by
      ext u
      constructor
      · rintro ⟨j, rfl⟩
        exact j.property
      · exact fun h => ⟨⟨u, h⟩, rfl⟩
    rw [← hr] at hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    refine ⟨T, hT, fun K hK => ⟨c, fun g => ?_⟩⟩
    rw [← hc, LinearMap.sum_apply]
    rfl

end Corners

namespace SourceFactor

variable (L : SourceFactor.{r,l}) (k : L.Idx) (n : ℕ) (U : Distribution (rationalPoints L.X.G))

/-- Only the selected label is subject to the bound on twist orbits. -/
def CosetPacket : Prop :=
  ∃ y : Fin n → L.I k → ℂˣ, SourceCosetExpansion L.X
    (offComponents L.ψ {k} ∪ {V | ∃ j l, V = L.ψ k (Torus.twist (L.d k) l (y j))}) U

theorem cosetPacket_iff :
    L.CosetPacket k n U ↔ SourceTwistExpansion L.C (offComponents L.ψ {k}) (L.ψ k) n U := by
  simp only [CosetPacket, sourceCosetExpansion_iff, L.tori.twist, SourceTwistExpansion,
    sourceTwistSpan, Function.comp_apply]

end SourceFactor
end Langlands.Stabilization.Ordinary.Spectral
