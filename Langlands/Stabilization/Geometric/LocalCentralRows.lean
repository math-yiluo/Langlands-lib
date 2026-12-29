import Langlands.Stabilization.Geometric.LocalCentralBasis
import Langlands.Stabilization.Geometric.LocalSourceTranslation

/-! # Translated unipotent rows at fixed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local Local.HeightChart Local.Weighted SourceHeight TranslatedUnipotent
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (G : SourceCentre X)

/-- The rational centre modulo the central subgroup of the character. -/
abbrev CentralQuotient := centralPoints X.G ⧸ G.Z.subgroupOf (centralPoints X.G)

def centreClass (w : centralPoints X.G) : G.CentralQuotient := QuotientGroup.mk w

theorem same_class {w v : centralPoints X.G} (he : G.centreClass w = G.centreClass v) :
    ∃ z : G.Z, G.pointOf z * w = v := by
  have hm : w⁻¹ * v ∈ G.Z.subgroupOf (centralPoints X.G) := QuotientGroup.eq.mp he
  refine ⟨⟨(w⁻¹ * v).val, hm⟩, ?_⟩
  apply Subtype.ext
  change (w.val⁻¹ * v.val) * w.val = v.val
  rw [← (SimultaneousTransfer.commute_of_mem_center w.property _).eq, mul_inv_cancel_left]

theorem translate_height (f : G.compactTests) (z : G.Z) (y : HeightImage X.α) :
    invariantMap (G.measures z) (G.sliceClass
      (y + (twistedHeight X.α).linear (Additive.ofMul z.val)) f) =
        (G.ζ z : ℂ)⁻¹ • G.sliceClass y f := by
  obtain ⟨p,hp⟩ := y.property
  have hy : (twistedHeight X.α).height p.toMul = y := by
    rw [HeightChart.height, show (twistedHeight X.α).origin = 0 from rfl, zero_add]
    exact Subtype.ext hp
  have he := G.slice_translate f z p.toMul
  rwa [height_mul_left, hy] at he

variable (meas : ∀ z : centralPoints X.G, Measures X z) (H : SourceHeight X)
  (h : X.α = Iso.refl X.G) {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))

/-- Evaluate a translate of a unipotent distribution on the unique relevant
height component of a test with prescribed central character. -/
def unipotentRow (w : centralPoints X.G) (j : J) : G.compactTests →ₗ[ℂ] ℂ :=
  ((b j).val.comp (invariantMap (meas w))).comp (G.sliceClass (H.height (H.centralParameter w).val))

include h in
theorem row_slice (f : G.compactTests) (w : centralPoints X.G) (j : J) (y : HeightImage X.α) :
    (b j).val (invariantMap (meas w) (G.sliceClass y f)) =
      point y (H.height (H.centralParameter w).val) * G.unipotentRow meas H b w j f := by
  have he := G.slice_basis (ofBasis meas H h b ∅) H H.centralParameter (fun _ => rfl) f w j y
  rw [ofBasis_apply, ofBasis_apply] at he
  exact he

private theorem single_shift {A : Type} [AddCommGroup A] {x y u : A} {a b : ℂ}
    (he : ∀ t, point (t + u) x * a = point t y * b) : a = b := by
  classical
  by_cases hx : x = y + u
  · simpa [point, hx] using he y
  · have hn : y ≠ x - u := fun h => hx (by rw [h, sub_add_cancel])
    have ha : a = 0 := by simpa [point, hn] using he (x - u)
    have hb : 0 = b := by simpa [point, hx] using he y
    exact ha.trans hb

include h in
theorem row_translate (f : G.compactTests) (z : G.Z) (w : centralPoints X.G) (j : J) :
    G.unipotentRow meas H b (G.pointOf z * w) j f =
      (G.ζ z : ℂ)⁻¹ * G.unipotentRow meas H b w j f := by
  apply single_shift (x := H.height (H.centralParameter (G.pointOf z * w)).val)
    (y := H.height (H.centralParameter w).val)
    (u := (twistedHeight X.α).linear (Additive.ofMul z.val))
  intro t
  rw [← G.row_slice meas H h, ← pull_mul, mul_left_comm (point t _), ← G.row_slice meas H h]
  have he := G.translate_height f z t
  change invariantMap (meas (G.pointOf z)) _ = _ at he
  rw [he, map_smul, map_smul, smul_eq_mul]

include h in
theorem row_vanish_iff (f : G.compactTests) (j : J) {w v : centralPoints X.G}
    (he : G.centreClass w = G.centreClass v) :
    G.unipotentRow meas H b v j f = 0 ↔ G.unipotentRow meas H b w j f = 0 := by
  obtain ⟨z, rfl⟩ := G.same_class he
  rw [G.row_translate meas H h, mul_eq_zero, or_iff_right (inv_ne_zero (Circle.coe_ne_zero _))]

variable (par : Set J) (s : G.CentralQuotient → centralPoints X.G)
  (hs : Function.RightInverse s G.centreClass)

include hs in
theorem zeroTests_iff_quotient (f : G.compactTests) :
    f ∈ G.zeroTests (ofBasis meas H h b par) ↔ ∀ q j, j ∈ par →
      G.unipotentRow meas H b (s q) j f = 0 := by
  rw [G.mem_zeroTests _ H H.centralParameter (fun _ => rfl)]
  simp_rw [ofBasis_apply]
  exact ⟨fun hf q => hf (s q), fun hf w j hj =>
    (G.row_vanish_iff meas H h b f j (hs (G.centreClass w))).mpr (hf _ j hj)⟩

include hs in
theorem doubleZeroTests_iff_quotient (f : G.compactTests) :
    f ∈ G.doubleZeroTests (ofBasis meas H h b par) ↔ ∀ q j,
      G.unipotentRow meas H b (s q) j f = 0 := by
  rw [G.mem_doubleZeroTests _ H H.centralParameter (fun _ => rfl)]
  simp_rw [ofBasis_apply]
  exact ⟨fun hf q => hf (s q), fun hf w j =>
    (G.row_vanish_iff meas H h b f j (hs (G.centreClass w))).mpr (hf _ j)⟩

include hs in
theorem unsZeroTests_iff_quotient (R : StableSource X) (f : G.compactTests) :
    f ∈ G.unsZeroTests (ofBasis meas H h b par) R ↔
      (∀ q j, j ∈ par → G.unipotentRow meas H b (s q) j f = 0) ∧
      ∀ i, (H.stable R).eval i (G.values (G.includeCompact f)) = 0 := by
  rw [G.mem_unsZeroTests _ H R, G.zeroTests_iff_quotient meas H h b par s hs]

end Langlands.Stabilization.Geometric.SourceCentre
