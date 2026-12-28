import Langlands.Stabilization.Geometric.LocalSourceTranslation
import Langlands.Stabilization.Geometric.LocalSourceSupport
import Langlands.Endoscopy.GeometricTransfer.CentralSupport

/-! # Compact support for rows with height-dependent input -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected
open private geometricMul from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
open private CentralTranslation.move_over from Langlands.Endoscopy.GeometricTransfer.CentralSupport

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (G : SourceCentre X) (C : SourceCentre M) (L : SourceLevi X M) (H : SourceHeight M)

/-- Multiplication by a central point respects equality of the stable
semisimple parameters, including on the nonsemisimple locus. -/
theorem central_parameter (z : centralPoints M.G) {x y : rationalPoints M.G}
    (h : H.param.P.value x = H.param.P.value y) :
    H.param.P.value (z.val * x) = H.param.P.value (z.val * y) := by
  have part (x : rationalPoints M.G) : ∃ s, TwistedSemisimple M.α s ∧
      H.param.P.value x = H.param.P.value s ∧
      H.param.P.value (z.val * x) = H.param.P.value (z.val * s) := by
    obtain ⟨s, _, hs, v, hv, hu, rfl⟩ := H.param.jordan.decomposes x
    refine ⟨s, hs, H.param.jordan.constant s hs v hv hu, ?_⟩
    have he := adjointAt_mul_of_mem_center M.α z.property
    have ho := CentralTranslation.move_over (SimultaneousTransfer.commute_of_mem_center z.property)
      he {s} (show z.val * (rationalTwist M.α).left v s ∈
        CentralTranslation.move z.val (overSemisimple M.α {s}) from
          ⟨_, ⟨s, rfl, hs, v, hv, hu, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨_, rfl, rfl⟩, ht, w, hw, hw', heq⟩ := ho
    exact (congrArg H.param.P.value heq.symm).trans (H.param.jordan.constant _ ht w hw hw')
  obtain ⟨s, hs, hxs, hzx⟩ := part x
  obtain ⟨t, ht, hyt, hzy⟩ := part y
  have sem (p) (hp : TwistedSemisimple M.α p) : TwistedSemisimple M.α (z.val * p) := by
    unfold TwistedSemisimple
    rw [adjointAt_mul_of_mem_center M.α z.property]
    exact hp
  rw [hzx,hzy]
  exact (H.param.classes _ _ (sem s hs) (sem t ht)).mpr (geometricMul z.property
    ((H.param.classes _ _ hs ht).mp (hxs.symm.trans (h.trans hyt))))

/-- Translate the whole locus, including the height condition, along with the row. -/
theorem shift_locus (z : C.Z) (p : L.L.regular) (hp : C.shift z p.val ∈ L.L.regular)
    {x : rationalPoints M.G} (hx : x ∈ locus H L p) :
    z.val * x ∈ locus H L ⟨C.shift z p.val, hp⟩ := by
  refine ⟨central_parameter H (C.pointOf z) (x := x) (y := p.val.val) hx.1, ?_⟩
  change (twistedHeight M.α).height (z.val * x) = (twistedHeight M.α).height (z.val * p.val.val)
  rw [height_mul_left, height_mul_left, hx.2]

theorem shift_disjoint (z : C.Z) (p : L.L.regular) (hp : C.shift z p.val ∈ L.L.regular)
    {K : Set (rationalPoints M.G)} (hd : Disjoint (locus H L p) (saturation C.Z K)) :
    Disjoint (locus H L ⟨C.shift z p.val, hp⟩) (saturation C.Z K) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨u, x, hxK, rfl⟩
  have he : C.shift z⁻¹ (C.shift z p.val) = p.val :=
    Subtype.ext (inv_mul_cancel_left z.val p.val.val)
  have hm : C.shift z⁻¹ (C.shift z p.val) ∈ L.L.regular := he.symm ▸ p.property
  have hy := C.shift_locus L H z⁻¹ ⟨_, hp⟩ hm hx
  rw [show (⟨C.shift z⁻¹ (C.shift z p.val), hm⟩ : L.L.regular) = p from Subtype.ext he] at hy
  exact Set.disjoint_left.mp hd hy ⟨z⁻¹ * u, x, hxK, (mul_smul z⁻¹ u x).symm⟩

/-- A slice with nonzero orbital class meets the support of the original test. -/
theorem slice_nonzero (f : G.compactTests) (y : HeightImage X.α) (h : G.sliceClass y f ≠ 0) :
    ∃ x ∈ tsupport f.val.val, (twistedHeight X.α).height x = y := by
  by_contra! he
  let D := twistedHeight X.α
  have hz : D.slice y f.val = 0 := by
    apply Subtype.ext
    funext x
    change point y (D.height x) * f.val.val x = 0
    by_cases hx : f.val.val x = 0
    · rw [hx, mul_zero]
    · rw [point, ite_eq_right (he x (subset_closure hx)), zero_mul]
  apply h
  change X.tests.classOf (D.slice y f.val) = 0
  rw [hz]
  exact map_zero X.tests.classOf

namespace Inclusion

variable {G C L} (e : Inclusion G C L)

/-- Covariance on the common regular locus, also for rows defined only there. -/
def Translates (r : L.L.regular → Dist X.tests) : Prop :=
  ∀ (z : C.Z) (p : L.L.regular) (x : X.tests.Q), r ⟨C.shift z p.val, e.shift_mem z p.val p.property⟩ x =
    r p (CentralTranslation.invariantMap (G.measures (e.lift z)) x)

variable {H} {E : H.Evaluations} {I : Dist M.tests →ₗ[ℂ] Dist X.tests}

theorem Covariant.translates (h : e.Covariant E I) :
    e.Translates (fun p => I (E.row p.val)) := fun z p => h z p.val p.property

variable (H)

/-- From compact support for each compact input to compact support for the
projected slices of a single test with fixed central character. -/
theorem projected_support (hZ : Function.Surjective e.lift)
    {r : L.L.regular → Dist X.tests} (h : e.Translates r)
    (b : SupportedOnCompact C.Z (locus H L) fun p x => r p x) :
    SupportedOnCompact C.Z (locus H L) fun p f => r p (G.inputAt L p.val f) := by
  intro f
  obtain ⟨K,hK,hf⟩ := (mem_centralCompact.mp f.property).2
  let D := twistedHeight X.α
  choose U hu hb using fun y => b (G.sliceClass y f)
  refine ⟨⋃ y ∈ D.height '' K, U y,
    (finite_height_image D hK).isCompact_biUnion fun y _ => hu y, ?_⟩
  intro p hp
  change r p (G.inputAt L p.val f) = 0
  by_cases hz : G.inputAt L p.val f = 0
  · rw [hz, map_zero]
  obtain ⟨x,hx,hheight⟩ := G.slice_nonzero f (D.height (L.L.chart.j p.val.val)) hz
  obtain ⟨u,hu',v,hv,rfl⟩ := hf hx
  obtain ⟨z,hz⟩ := hZ (⟨u,hu'⟩ : G.Z)⁻¹
  let q : L.L.regular := ⟨C.shift z p.val, e.shift_mem z p.val p.property⟩
  have he : D.height (L.L.chart.j q.val.val) = D.height v := by
    change D.height (L.L.chart.j (C.shift z p.val).val) = _
    rw [e.point, hz, height_mul_left, ← hheight]
    change D.height (u * v) + D.linear (Additive.ofMul u⁻¹) = _
    rw [height_mul_left, ofMul_inv, map_neg, add_neg_cancel_right]
  have hm : U (D.height v) ⊆ ⋃ y ∈ D.height '' K, U y :=
    subset_iUnion₂_of_subset (D.height v) ⟨v,hv,rfl⟩ Subset.rfl
  have hd := C.shift_disjoint L H z p q.property (hp.mono_right (saturation_mono _ hm))
  have ht : r q (G.inputAt L q.val f) = 0 := by
    change r q (G.sliceClass (D.height (L.L.chart.j q.val.val)) f) = 0
    rw [he]
    exact hb _ q hd
  change r ⟨C.shift z p.val, e.shift_mem z p.val p.property⟩ (G.inputAt L (C.shift z p.val) f) = 0 at ht
  rw [h z p, e.input_translate, map_smul, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (Circle.coe_ne_zero _))

/-- Apply the bound on a restricted domain, for instance the common kernel of
parabolic translates or its unstable part. -/
theorem restricted_support (hZ : Function.Surjective e.lift)
    {r : L.L.regular → Dist X.tests} (h : e.Translates r)
    (b : SupportedOnCompact C.Z (locus H L) fun p x => r p x)
    (A : Submodule ℂ G.compactTests) (c : A → L.L.regular → ℂ)
    (he : ∀ f p, c f p = r p (G.inputAt L p.val f.val)) :
    SupportedOnCompact C.Z (locus H L) fun p f => c f p := by
  intro f
  obtain ⟨U,hu,hU⟩ := e.projected_support H hZ h b f.val
  exact ⟨U,hu,fun p hd => (he f p).trans (hU p hd)⟩

end Inclusion
end Langlands.Stabilization.Geometric.SourceCentre
