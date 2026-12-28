import Langlands.Stabilization.Geometric.LocalSourceSlices
import Langlands.Stabilization.Local.Weighted.LeviHeightProof

/-! # Central equivariance of weighted values on projected height slices -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (G : SourceCentre X) (C : SourceCentre M) (L : SourceLevi X M)

/-- Identify the specified central points and characters via the Levi inclusion. -/
structure Inclusion where
  lift : C.Z → G.Z
  val : ∀ z, (lift z).val = L.L.chart.i z.val
  character : ∀ z, G.ζ (lift z) = C.ζ z

/-- The compact input is taken at the ambient height of the Levi argument. -/
def inputAt (p : Regular M.α) : G.compactTests →ₗ[ℂ] X.tests.Q :=
  G.sliceClass ((twistedHeight X.α).height (L.L.chart.j p.val))

theorem inputAt_eq (H : SourceHeight M) (p : Regular M.α) :
    G.inputAt L p = G.sliceClass (leviHeight L.L (H.height (H.parameter.index p))) := by
  exact congrArg (G.sliceClass) ((leviHeight_point L.L p.val).symm.trans
    (congrArg (leviHeight L.L) (H.factors p)))

theorem slice_translate (f : G.compactTests) (z : G.Z) (p : rationalPoints X.G) :
    CentralTranslation.invariantMap (G.measures z)
      (G.sliceClass ((twistedHeight X.α).height (z.val * p)) f) =
        (G.ζ z : ℂ)⁻¹ • G.sliceClass ((twistedHeight X.α).height p) f := by
  let D := twistedHeight X.α
  let g := G.includeCompact f
  have he : CentralTranslation.source X (G.pointOf z) (D.slice (D.height (z.val * p)) g.val) =
      (G.ζ z : ℂ)⁻¹ • D.slice (D.height p) g.val := by
    apply Subtype.ext
    funext x
    change point (D.height (z.val * p)) (D.height (z.val * x)) * g.val.val (z.val * x) =
      (G.ζ z : ℂ)⁻¹ * (point (D.height p) (D.height x) * g.val.val x)
    rw [height_mul_left, height_mul_left, mem_centralAc.mp g.property z x]
    by_cases h : D.height x = D.height p
    · simp [point, h]
    · have h' : D.height x + D.linear (Additive.ofMul z.val) ≠
          D.height p + D.linear (Additive.ofMul z.val) := fun e => h (add_right_cancel e)
      simp [point, h, h']
  exact (congrArg X.tests.classOf he).trans (map_smul X.tests.classOf _ _)

namespace Inclusion

variable {G C L} (e : Inclusion G C L) (E : H.Evaluations)
  (I : Dist M.tests →ₗ[ℂ] Dist X.tests)

theorem point (z : C.Z) (p : Regular M.α) :
    L.L.chart.j (C.shift z p).val = (e.lift z).val * L.L.chart.j p.val := by
  change L.L.chart.j (z.val * p.val) = _
  rw [e.val, L.L.origin, L.L.origin p.val, map_mul, mul_assoc]

include e in
theorem shift_mem (z : C.Z) (p : Regular M.α) (hp : p ∈ L.L.regular) :
    C.shift z p ∈ L.L.regular := by
  change Nonempty (RegularModel X.α (L.L.chart.j (C.shift z p).val))
  rw [e.point]
  exact (G.shift (e.lift z) (L.L.ambient ⟨p, hp⟩)).property

include e in
theorem input_translate (z : C.Z) (p : Regular M.α) (f : G.compactTests) :
    CentralTranslation.invariantMap (G.measures (e.lift z)) (G.inputAt L (C.shift z p) f) =
      (C.ζ z : ℂ)⁻¹ • G.inputAt L p f := by
  rw [inputAt, e.point, G.slice_translate, e.character]
  rfl

/-- Translation of the compact weighted distribution with the orbital class
pulled back on the ambient side. -/
def Covariant : Prop :=
  ∀ (z : C.Z) (p : Regular M.α), p ∈ L.L.regular → ∀ x : X.tests.Q,
    I (E.row (C.shift z p)) x = I (E.row p) (CentralTranslation.invariantMap
      (G.measures (e.lift z)) x)

theorem Covariant.sub {E : H.Evaluations} {I J : Dist M.tests →ₗ[ℂ] Dist X.tests}
    (hi : e.Covariant E I) (hj : e.Covariant E J) : e.Covariant E (I - J) := by
  intro z p hp x
  simp only [LinearMap.sub_apply, hi z p hp, hj z p hp]

theorem regular_data (h : e.Covariant E I) (f : G.compactTests) :
    C.RegularData L.L.regular (fun p => I (E.row p) (G.inputAt L p f)) := by
  refine ⟨e.shift_mem, fun z p hp => ?_⟩
  rw [h z p hp, e.input_translate, map_smul, smul_eq_mul]

end Inclusion
end Langlands.Stabilization.Geometric.SourceCentre
