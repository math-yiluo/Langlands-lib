import Langlands.Stabilization.Geometric.LocalAuxiliaryGerms
import Langlands.Stabilization.Local.AlmostCompact
import Langlands.Topology.LocallyProfiniteProof

/-! # Almost compact stable orbital functions on the auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted HarishChandraSchwartz AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}

private theorem uniform_over_support (f : Y.E.testSpace Y.S.χ) :
    ∀ᶠ a in 𝓝 ((1, 1) : rationalPoints Y.J × rationalPoints Y.J),
      ∀ y ∈ Y.E.project '' Function.support f.val, ∀ p, Y.E.project p = y →
        f.val (a.1 * p * a.2) = f.val p := by
  refine (projectedSupport Y.S f).eventually_forall_of_forall_eventually ?_
  rintro _ ⟨p, _, rfl⟩
  let T := rationalPoints Y.J
  have hf := (IsLocallyConstant.iff_eventually_eq f.val).mp f.property.1 p
  have hmul : Tendsto (fun z : (T × T) × T => z.1.1 * z.2 * z.1.2)
      (𝓝 ((1, 1), p)) (𝓝 p) := by
    have h : Continuous fun z : (T × T) × T => z.1.1 * z.2 * z.1.2 :=
      (continuous_fst.fst.mul continuous_snd).mul continuous_fst.snd
    simpa only [one_mul, mul_one] using h.tendsto ((1, 1), p)
  have hb := (hmul.eventually hf).and ((continuous_snd.tendsto ((1, 1), p)).eventually hf)
  rw [nhds_prod_eq] at hb
  obtain ⟨U, hu, V, hv, huv⟩ := mem_prod_iff.mp hb
  have hπ : Y.E.project '' V ∈ 𝓝 (Y.E.project p) :=
    Y.S.action.openMap.image_mem_nhds hv
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hu hπ] with z hz q hq
  obtain ⟨x, hx, hpx⟩ := hz.2
  have hker : q * x⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hq, hpx, mul_inv_cancel]
  rw [Y.S.action.kernel] at hker
  obtain ⟨c, hc⟩ := hker
  have he : Y.E.includeCenter c * x = q := by rw [hc, inv_mul_cancel_right]
  have hcomm : Y.E.includeCenter c * z.1.1 = z.1.1 * Y.E.includeCenter c :=
    (SimultaneousTransfer.commute_of_mem_center (Y.E.central _ c) z.1.1).eq
  have h := huv (show (z.1, x) ∈ U ×ˢ V from ⟨hz.1, hx⟩)
  change f.val (z.1.1 * q * z.1.2) = f.val q
  rw [← he, ← mul_assoc, ← hcomm, mul_assoc, mul_assoc, f.property.2.1, f.property.2.1]
  rw [← mul_assoc z.1.1]
  exact congrArg (_ * ·) (h.1.trans h.2.symm)

/-- A compact auxiliary test has one level even when the auxiliary central
kernel is noncompact. -/
theorem auxiliary_uniform (f : Y.E.testSpace Y.S.χ) :
    ∃ K : CompactOpenSubgroup (rationalPoints Y.J), IsBiInvariant K.toSubgroup f.val := by
  let : TotallyDisconnectedSpace (rationalPoints Y.J) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F Y.J.X
  have h := uniform_over_support (Y := Y) f
  rw [nhds_prod_eq] at h
  obtain ⟨U, hu, V, hv, huv⟩ := mem_prod_iff.mp h
  obtain ⟨K, hc, hk⟩ := (Topology.LocallyProfiniteProof.vanDantzig (rationalPoints Y.J)).mp
    Topology.isLocallyProfinite_of_mathlib |>.2 _ (inter_mem hu hv)
  have key (a : rationalPoints Y.J) (ha : a ∈ K) (b : rationalPoints Y.J) (hb : b ∈ K)
      (x) (hx : f.val x ≠ 0) : f.val (a * x * b) = f.val x :=
    huv (show (a, b) ∈ U ×ˢ V from ⟨(hk ha).1, (hk hb).2⟩) _ ⟨x, hx, rfl⟩ x rfl
  refine ⟨⟨K, hc⟩, fun a ha b hb x => ?_⟩
  by_cases hx : f.val x = 0
  · by_cases hy : f.val (a * x * b) = 0
    · exact hy.trans hx.symm
    · have he := key _ (K.inv_mem ha) _ (K.inv_mem hb) _ hy
      rw [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] at he
      exact he.symm
  · exact key _ ha _ hb x hx

/-- The chart height on the extension factors through the semisimple parameter
of its projection. -/
structure AuxiliaryHeight (Y : StableSpace F) (B : Type) [AddCommGroup B] where
  fibres : StableFibres Y
  chart : HeightChart (rationalPoints Y.J) B
  height : fibres.T → B
  loc : IsLocallyConstant height
  factors : ∀ p, chart.height p = height (fibres.Q.value (Y.E.project p))

namespace AuxiliaryHeight

variable {B : Type} [AddCommGroup B] (H : AuxiliaryHeight Y B)

/-- Uniform smoothness on the whole extension, with the compact support and
central transformation law of `Auxiliary.testSpace` on each height fibre. -/
def tests : Submodule ℂ (rationalPoints Y.J → ℂ) where
  carrier := {f | (∃ K : CompactOpenSubgroup (rationalPoints Y.J), IsBiInvariant K.toSubgroup f) ∧
    ∀ y, H.chart.cut (HeightChart.point y) f ∈ Y.E.testSpace Y.S.χ}
  zero_mem' := by
    refine ⟨auxiliary_uniform (Y := Y) 0, fun y => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro f g ⟨⟨K, hf⟩, sf⟩ ⟨⟨L, hg⟩, sg⟩
    refine ⟨⟨K.inf L, (hf.mono (K.inf_le_left L)).add (hg.mono (K.inf_le_right L))⟩, fun y => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (sf y) (sg y)
  smul_mem' := by
    rintro c f ⟨⟨K, hf⟩, sf⟩
    refine ⟨⟨K, hf.smul c⟩, fun y => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ _ (sf y)

/-- The height is unchanged along the auxiliary central kernel. -/
theorem height_central (c : rationalPoints Y.E.C.toGrp) (p : rationalPoints Y.J) :
    H.chart.height (Y.E.includeCenter c * p) = H.chart.height p := by
  have hc : Y.E.includeCenter c ∈ Y.E.project.ker := by
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  rw [H.factors, H.factors, map_mul, MonoidHom.mem_ker.mp hc, one_mul]

theorem central (f : H.tests) (c : rationalPoints Y.E.C.toGrp) (p : rationalPoints Y.J) :
    f.val (Y.E.includeCenter c * p) = ((Y.S.χ c)⁻¹ : ℂˣ).val * f.val p := by
  classical
  let g : Y.E.testSpace Y.S.χ := ⟨_, f.property.2 (H.chart.height p)⟩
  have he := g.property.2.1 c p
  simpa only [g, HeightChart.cut, LinearMap.coe_mk, AddHom.coe_mk, H.height_central,
    HeightChart.point, ite_true, one_mul] using he

/-- The family of compact stable orbital classes of the slices. -/
def slices : H.tests →ₗ[ℂ] (B → Y.tests.Q) :=
  LinearMap.pi fun y => Y.tests.classOf.comp
    (((H.chart.cut (HeightChart.point y)).comp H.tests.subtype).codRestrict
      (Y.E.testSpace Y.S.χ) (fun f => f.property.2 y))

/-- Stable almost compact orbital functions realized by a single test upstairs. -/
abbrev orbital := LinearMap.range H.slices

abbrev parameter := stableTests Y.s H.fibres.Q

theorem slice_eq_cut (y : B) (f : Y.E.testSpace Y.S.χ) :
    H.chart.cut (HeightChart.point y) f.val =
      (H.parameter.cut (H.loc.isClopen_fiber y) f).val := by
  classical
  have he := H.parameter.cut_fn (H.loc.isClopen_fiber y) f
  change (H.parameter.cut (H.loc.isClopen_fiber y) f).val = _ at he
  rw [he]
  funext p
  change HeightChart.point y (H.chart.height p) * f.val p = _
  rw [H.factors, HeightChart.point]
  split
  · next hy =>
      rw [one_mul, Set.indicator_of_mem (show p ∈ H.parameter.point ⁻¹' {x | H.height x = y} from hy)]
      rfl
  · next hy =>
      rw [zero_mul, Set.indicator_of_notMem
        (show p ∉ H.parameter.point ⁻¹' {x | H.height x = y} from hy)]

/-- Compact orbital functions are almost compact. -/
def ofCompact : Y.tests.Q →ₗ[ℂ] H.orbital :=
  (LinearMap.pi fun y => H.parameter.project (H.loc.isClopen_fiber y)).codRestrict H.orbital (by
    intro x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    let g : Y.E.testSpace Y.S.χ := f
    have hm : g.val ∈ H.tests := by
      refine ⟨auxiliary_uniform (Y := Y) g, fun y => ?_⟩
      rw [H.slice_eq_cut]
      exact (H.parameter.cut (H.loc.isClopen_fiber y) g).property
    refine ⟨⟨_, hm⟩, ?_⟩
    funext y
    change Y.tests.classOf _ = H.parameter.project _ (Y.tests.classOf g)
    rw [ClopenTests.project_classOf]
    exact congrArg Y.tests.classOf (Subtype.ext (H.slice_eq_cut y g)))

/-- Regular evaluation reads the component at the height of the class. -/
def eval (i : Y.tests.Index) : H.orbital →ₗ[ℂ] ℂ :=
  (Y.tests.eval i).comp ((LinearMap.proj (H.height (H.parameter.index i))).comp H.orbital.subtype)

@[simp] theorem eval_ofCompact (i : Y.tests.Index) (u : Y.tests.Q) :
    H.eval i (H.ofCompact u) = Y.tests.eval i u := by
  classical
  exact (H.parameter.eval_project (H.loc.isClopen_fiber (H.height (H.parameter.index i))) u i).trans
    (ite_eq_left rfl)

theorem ofCompact_injective : Function.Injective H.ofCompact := by
  intro u v h
  apply (orbitalQuotient Y.tests).2
  intro i
  rw [← H.eval_ofCompact i u, ← H.eval_ofCompact i v, h]

/-- A slice of an almost compact function has no orbital values off that height. -/
theorem eval_slice (u : H.orbital) (y : B) (i : Y.tests.Index)
    [Decidable (H.height (H.parameter.index i) = y)] :
    Y.tests.eval i (u.val y) = if H.height (H.parameter.index i) = y then H.eval i u else 0 := by
  classical
  split
  · next hi => subst y; rfl
  · next hi =>
      obtain ⟨f, hf⟩ := u.property
      let g : Y.E.testSpace Y.S.χ := ⟨_, f.property.2 y⟩
      have hg : H.parameter.cut (H.loc.isClopen_fiber y) g = g := by
        apply Subtype.ext
        rw [← H.slice_eq_cut]
        funext p
        change HeightChart.point y (H.chart.height p) *
          (HeightChart.point y (H.chart.height p) * f.val p) =
            HeightChart.point y (H.chart.height p) * f.val p
        unfold HeightChart.point
        split <;> simp
      rw [← hf]
      change Y.tests.eval i (Y.tests.classOf g) = 0
      have he := H.parameter.eval_project (H.loc.isClopen_fiber y) (Y.tests.classOf g) i
      erw [ClopenTests.project_classOf, hg, ite_eq_right (show H.parameter.index i ∉
        {x | H.height x = y} from hi)] at he
      exact he

/-- Tests of the ambient auxiliary regular locus determine all height slices. -/
theorem ext [CharZero F] {V : StableSpace F} (A : TargetLevi V Y) {u v : H.orbital}
    (he : ∀ i : A.W.up.regular, H.eval i.val u = H.eval i.val v) : u = v := by
  classical
  apply Subtype.ext
  funext y
  apply StableRestriction.eq_of_eval A.W Y.s Y.coherent Y.central stableSeparation
  intro i
  erw [H.eval_slice u y i.val, H.eval_slice v y i.val, he i]

end AuxiliaryHeight

#check AuxiliaryHeight

end Langlands.Stabilization.Geometric
