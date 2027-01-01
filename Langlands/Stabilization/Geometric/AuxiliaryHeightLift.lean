import Langlands.Stabilization.Geometric.AuxiliaryHeightCut
import Langlands.Stabilization.Geometric.LocalAuxiliaryProjectedSupport

/-! # Projected support for stable representatives of the supplementary map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup twistedPointTotallyDisconnected

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {Y : StableSpace k} {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R] {A : Type*} [TopologicalSpace A]

namespace AuxiliaryHeight.FullCentre

variable [TotallyDisconnectedSpace (rationalPoints Y.J)] (Z : FullCentre Y) (D : HeightChart (rationalPoints Y.J) R)

/-- Full central tests with compact support modulo the lifted centre over
compact subsets of the specified projected height space. -/
def supportedTests (a : rationalPoints Y.J → A) : Submodule ℂ (Z.tests D) :=
  (heightSupport Z.lifts a).comap (D.ac.subtype.comp (Z.tests D).subtype)

end AuxiliaryHeight.FullCentre

namespace AuxiliaryProjection

variable [CharZero k] {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J) (P : AuxiliaryProjection L G e H Z)
  {D : HeightChart (rationalPoints e.Y.J) R}
  (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests)

/-- A finite set of source heights works for all regular arguments of one input. -/
theorem regular_saturation (hZ : Function.Surjective P.lift) (f : G.zeroTests T) :
    ∃ S : Set (HeightImage X.α), S.Finite ∧ ∀ i : Regular e.Y.φ,
      SupplementaryDatum.regularAt (e := e) H (P.input T) U f i ≠ 0 →
      H.height (H.parameter.index i) ∈ centralSaturation H.chart Z.lifts P.ambient S := by
  obtain ⟨K,hK,hf⟩ := (mem_centralCompact.mp f.val.property).2
  let C := twistedHeight X.α
  refine ⟨C.height '' K,finite_height_image C hK,fun i hn => ?_⟩
  let b := H.height (H.parameter.index i)
  have hx : G.sliceClass (P.ambient b) f.val ≠ 0 := by
    intro he
    apply hn
    change U ⟨_, eval_mem_stableGeom H.fibres i⟩ (G.sliceClass (P.ambient b) f.val) = 0
    rw [he,map_zero]
  obtain ⟨x,hx,hh⟩ := G.slice_nonzero f.val _ hx
  obtain ⟨u,hu,v,hv,rfl⟩ := hf hx
  obtain ⟨z,he⟩ := hZ (⟨u,hu⟩ : G.Z)⁻¹
  refine ⟨z,v,hv,Eq.symm ?_⟩
  change leviHeight L.L (P.project (b + _)) = _
  rw [P.translate,he]
  change P.ambient b + C.linear (Additive.ofMul u⁻¹) = _
  rw [← hh,height_mul_left,ofMul_inv,map_neg,add_neg_cancel_right]

variable [TotallyDisconnectedSpace (rationalPoints e.Y.J)] (h : H.HeightComparison D)
  (p : B → A) (hz : ∀ (z : Z.lifts) y, p (y + H.chart.linear (Additive.ofMul z.val)) = p y)
  (hfin : ∀ S : Set (HeightImage X.α), S.Finite → ∀ K : Set A, IsCompact K →
    (Set.range H.chart.height ∩ (p ⁻¹' K ∩ P.ambient ⁻¹' S)).Finite)

include hz hfin in
/-- Support at projected heights without changing any of the stable slices. -/
theorem supported_representative (hZ : Function.Surjective P.lift) (f : G.zeroTests T)
    (u : H.orbital) (hu : u ∈ Z.orbital h)
    (he : ∀ δ, H.pairing δ u = H.byStableHeight (P.input T) U δ f) :
    ∃ g : Z.supportedTests D (p ∘ H.chart.height), Z.values h g.val = u := by
  obtain ⟨g,rfl⟩ := hu
  obtain ⟨S,hS,hs⟩ := P.regular_saturation T U hZ f
  let w := Z.toKernel h g
  have hw : IsEquivariant Z.lifts Z.ζ w.val := mem_centralAc.mp g.property
  let t := H.ambientCut Z P.ambient S w
  have ht : t.val ∈ D.ac := H.ambientCut_ac Z P.ambient S D h.descends w g.val.property
  let a : Z.tests D := ⟨⟨t.val,ht⟩,mem_centralAc.mpr
    (H.ambientCut_equivariant Z P.ambient S w hw)⟩
  refine ⟨⟨a,H.ambientCut_support Z P.ambient S p hz (hfin S hS) w hw⟩,?_⟩
  apply Subtype.ext
  change H.slices t = H.slices w
  apply H.ambientCut_preserves Z P.ambient S (separates_of_dense dense_univ) w
  intro i _ hn
  apply hs i
  have eq : H.eval i (Z.values h g) = SupplementaryDatum.regularAt (e := e) H (P.input T) U f i :=
    (H.pairing_eval i _).symm.trans ((he _).trans (H.byStableHeight_regular (P.input T) U i f))
  exact fun h0 => hn (eq.trans h0)

private theorem split_range {E F : Type*} [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid F] [Module ℂ F] (q : E →ₗ[ℂ] F) :
    ∃ j : LinearMap.range q →ₗ[ℂ] E, q.rangeRestrict.comp j = LinearMap.id := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℂ
  exact q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict

include hz hfin in
/-- Choose a linear lift through the image of the supported tests. It vanishes
on the entire kernel of the given orbital map. -/
theorem supportedLift (hZ : Function.Surjective P.lift)
    {V : Submodule ℂ H.orbital} (hv : V ≤ Z.orbital h) (ε : G.zeroTests T →ₗ[ℂ] V)
    (he : ∀ f δ, H.pairing δ (ε f).val = H.byStableHeight (P.input T) U δ f) :
    ∃ r : G.zeroTests T →ₗ[ℂ] Z.supportedTests D (p ∘ H.chart.height),
      (∀ f, Z.values h (r f).val = (ε f).val) ∧ LinearMap.ker r = LinearMap.ker ε := by
  let q := (Z.values h).comp (Z.supportedTests D (p ∘ H.chart.height)).subtype
  have hm (f) : (ε f).val ∈ LinearMap.range q :=
    P.supported_representative T U h p hz hfin hZ f _ (hv (ε f).property) (he f)
  let t := (V.subtype.comp ε).codRestrict (LinearMap.range q) hm
  obtain ⟨j,hj⟩ := split_range q
  have hr (f) : Z.values h ((j.comp t) f).val = (ε f).val :=
    congrArg Subtype.val (LinearMap.congr_fun hj (t f))
  refine ⟨j.comp t,hr,le_antisymm ?_ ?_⟩
  · intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    apply Subtype.ext
    rw [← hr,hf]
    exact map_zero (Z.values h)
  · intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have ht : t f = 0 := Subtype.ext (congrArg (fun y : V => y.val) hf)
    rw [LinearMap.comp_apply,ht,map_zero]

include hz hfin in
/-- Preserve the vanishing for a nonelliptic localization at the level of
functions, as well as every geometric pairing. -/
theorem supplementary_lift {F : Type} [Field F] [NumberField F] {E : Setting F}
    {d : E.Datum} {v : FinitePlace F} (a : SupplementaryDatum d v e)
    (hZ : Function.Surjective P.lift)
    {V : Submodule ℂ H.orbital} (hv : V ≤ Z.orbital h) (ε : G.zeroTests T →ₗ[ℂ] V)
    (he : a.RealizesAt (P.input T) U ε) :
    ∃ r : G.zeroTests T →ₗ[ℂ] Z.supportedTests D (p ∘ H.chart.height),
      (∀ f, Z.values h (r f).val = (ε f).val) ∧
      (∀ f δ, H.pairing δ (Z.values h (r f).val) = H.byStableHeight (P.input T) U δ f) ∧
      (¬ (d.localize (.inr v)).IsElliptic → r = 0) := by
  obtain ⟨r,hr,hker⟩ := P.supportedLift T U h p hz hfin hZ hv ε he.1
  refine ⟨r,hr,fun f δ => by rw [hr,he.1],fun hn => ?_⟩
  apply LinearMap.ker_eq_top.mp
  rw [hker,he.2 hn,LinearMap.ker_zero]

end AuxiliaryProjection
end Langlands.Stabilization.Geometric
