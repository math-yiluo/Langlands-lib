import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.Stabilization.Local.Weighted.Equivariant
import Langlands.Endoscopy.GeometricTransfer.FiniteOrbits
import Langlands.Endoscopy.SimultaneousTransfer.SourceCutoff

/-! # Almost compact classes of the twisted source and geometric distributions -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : SourceSpace F)

/-- The clopen union of rational orbits above a set of twisted heights. -/
def heightOrbitCut (S : Set (HeightImage A.α)) : OrbitCut (rationalTwist A.α) where
  carrier := (twistedHeight A.α).height ⁻¹' S
  clopen := by
    have hl : IsLocallyConstant (twistedHeight A.α).height :=
      (twistedHeight A.α).loc.comp ((twistedHeight A.α).origin + ·)
    exact ⟨isOpen_compl_iff.mp (hl Sᶜ), hl S⟩
  saturated g x := by
    have he : (twistedLog A.α) (Additive.ofMul ((rationalTwist A.α).conj g x)) =
        (twistedLog A.α) (Additive.ofMul x) := by
      funext χ
      change (localHeight A.G (g⁻¹ * x * rationalPoints.map A.α.hom g)).toAdd χ.val =
        (localHeight A.G x).toAdd χ.val
      rw [map_mul (localHeight A.G), map_mul (localHeight A.G), map_inv (localHeight A.G)]
      change -(localHeight A.G g).toAdd χ.val + (localHeight A.G x).toAdd χ.val +
        (localHeight A.G (rationalPoints.map A.α.hom g)).toAdd χ.val = _
      rw [← localHeight_restrict, χ.property]
      abel
    have hh : (twistedHeight A.α).height ((rationalTwist A.α).conj g x) =
        (twistedHeight A.α).height x := by
      apply congrArg ((twistedHeight A.α).origin + ·)
      exact Subtype.ext he
    simp only [Set.mem_preimage, hh]

/-- Compact forms are exactly the regular, discriminant-normalized orbital
integrals in the source of simultaneous transfer. -/
def sourceChart : OrbitalChart (twistedHeight A.α) (Regular A.α) where
  haar := A.tests.haar
  ht p := (twistedHeight A.α).height p.val
  value := A.D.normalized A.d
  atHeight p b f := by
    let C := twistedHeight A.α
    let a := C.height p.val
    let U := heightOrbitCut A {a}
    have he (g : SchwartzBruhat (rationalPoints A.G)) :
        A.D.normalized A.d p (U.cut g) = A.D.normalized A.d p g := by
      exact (U.normalized A.d p g).trans (ite_eq_left (show p.val ∈ U.carrier from rfl))
    have hc : U.cut (C.compactCut b f) = b a • U.cut f := by
      apply Subtype.ext
      funext x
      change U.carrier.indicator (C.compactCut b f) x = b a * U.carrier.indicator f x
      by_cases hx : x ∈ U.carrier
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        change b (C.height x) * f x = b a * f x
        rw [show C.height x = a from hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    change A.D.normalized A.d p (C.compactCut b f) = b a * A.D.normalized A.d p f
    rw [← he (C.compactCut b f), hc, map_smul, he, smul_eq_mul]

/-- Support on the almost compact quotient is read on representatives. -/
def almostOn (O : Set (rationalPoints A.G)) : Submodule ℂ (Dist (sourceChart A).almost) :=
  onSet (A := (sourceChart A).almost) (twistedHeight A.α).ac.subtype id O

/-- The finite rational orbit support condition for almost compact tests. -/
def almostGeom : Submodule ℂ (Dist (sourceChart A).almost) :=
  geom (A := (sourceChart A).almost) (rationalTwist A.α) (twistedHeight A.α).ac.subtype id

/-- Restriction to compact classes, preserving the same support witness. -/
def restrictGeom : almostGeom A →ₗ[ℂ] sourceGeom A :=
  ((sourceChart A).ofCompact.dualMap.comp (almostGeom A).subtype).codRestrict _ (by
    rintro ⟨δ, O, ho, hδ⟩
    exact ⟨O, ho, fun f hf => hδ ((twistedHeight A.α).includeTest f) hf⟩)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.sourceChart
#check Langlands.Stabilization.Local.Weighted.restrictGeom
