import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Construction and uniqueness of the map on the exceptional vanishing subspace -/

noncomputable section
open Classical Filter

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted
open HarmonicAnalysis HarishChandraSchwartz

universe u v w z t r

/-- A compact class and its image among the almost compact classes have the
same orbital values: the cutoff at the height of an orbital form does not
change that form on a compact test. -/
private theorem eval_ofCompact (M : LeviChart.{u,v,w}) (i : M.Index) (x : M.orb.compact.Q) :
    M.orb.almost.eval i (M.orb.ofCompact x) = M.orb.compact.eval i x := by
  obtain ⟨f, rfl⟩ := M.orb.compact.kernel.mkQ_surjective x
  change M.orb.value i (M.height.compactCut (HeightChart.point (M.orb.ht i)) f) =
    M.orb.value i f
  rw [M.orb.atHeight]
  simp [HeightChart.point]

/-- The inclusion of compact orbital classes among the almost compact ones is
injective, by separation of the compact orbital quotient. -/
private theorem ofCompact_injective (M : LeviChart.{u,v,w}) :
    Function.Injective M.orb.ofCompact := by
  intro x y he
  apply (orbitalQuotient M.orb.compact).2
  intro i
  rw [← eval_ofCompact M, ← eval_ofCompact M, he]

variable {M : LeviChart.{u,v,w}} {B : Tests.{u,w}} {Y : Type z} [TopologicalSpace Y]
    {p : M.Index → Y} {Z : Type t} [TopologicalSpace Z] {q : B.Index → Z} {X : Set Z}
    {V : Set M.Index} {I IE : Dist M.orb.compact →ₗ[ℂ] Dist B}
    (D : GeometricData.{u,v,w,z,t,r} M B p q X V I IE) {θ : B.Q →ₗ[ℂ] M.orb.almost.Q}

include D in
theorem GeometricData.injective_values (hd : DetectionStatement.{u,v,w,z}) :
    Function.Injective (values M V) := by
  intro x x' h
  exact hd M p V D.detects x x' fun i hi => congrFun h ⟨i, hi⟩

include D in
theorem GeometricData.patched [ZeroDimensionalSpace Y] (hl : LocalDefectStatement.{u,w,z,t,r})
    (hp : PatchStatement.{u,v,w,z}) (hout : Away M B p q X V I IE θ) (f : tests00 B q X) :
    ∃ c, regularDefect M B V I IE f.val = values M V (θ f.val + M.orb.ofCompact c) := by
  have hloc : ∀ y, ∃ φ : M.orb.compact.Q,
      ∀ᶠ δ in equisingularNear M.orb.compact p {y} D.E, (IE - I) δ f.val = δ φ := by
    intro y
    let := D.finite y
    obtain ⟨φ, hφ⟩ := hl M.orb.compact B p y D.E q X I IE (D.germs y)
    exact ⟨φ f.val, (hφ f.val f.property).1.mono fun _ h => h.2⟩
  obtain ⟨c, hc⟩ := hp M p D.param D.E V D.support ((IE - I).flip f.val) (θ f.val)
    hloc (hout f.val f.property)
  exact ⟨c, funext fun i => hc i.val i.property⟩

include D in
theorem GeometricData.lift_identity (hl : LocalDefectStatement.{u,w,z,t,r})
    (he : EvaluationStatement.{u,v,w,z}) (hg : EvaluationGermStatement.{u,v,w,z})
    {R} (hR : D.param.IsEvaluation R) (f : tests00 B q X) (x : M.orb.almost.Q)
    (hx : values M V x = regularDefect M B V I IE f.val)
    (δ : Dist M.orb.compact) (hδ : δ ∈ supportedOn M.orb.compact p Set.univ) :
    (IE - I) δ f.val = R δ x := by
  have hreg : Set.EqOn ((IE - I).flip f.val) (R.flip x) (M.orb.compact.eval '' V) := by
    rintro _ ⟨i, hi, rfl⟩
    change (IE - I) (M.orb.compact.eval i) f.val = R (M.orb.compact.eval i) x
    rw [((he M p D.param).2 R hR).1]
    exact congrFun hx.symm ⟨i, hi⟩
  refine Submodule.iSup_induction (fun y : (Set.univ : Set Y) =>
    geometricAt M.orb.compact (Endoscopy.Weighted.classFilter p y.val))
    (motive := fun d => (IE - I) d f.val = R d x) hδ ?_ ?_ ?_
  · intro y d hd
    let := D.finite y.val
    obtain ⟨φ, hφ⟩ := hl M.orb.compact B p y.val D.E q X I IE (D.germs y.val)
    apply (hφ f.val f.property).2 V (D.detects y.val) D.support (R.flip x)
      (hg M p D.param R hR x y.val) (fun _ h => LinearMap.eqOn_span hreg h) d
    exact (le_iSup (fun c : ({y.val} : Set Y) =>
      geometricAt M.orb.compact (Endoscopy.Weighted.classFilter p c.val)) ⟨y.val, rfl⟩) hd
  · simp
  · intro a b ha hb
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]

theorem representatives (ε : tests00 B q X →ₗ[ℂ] M.orb.almost.Q) :
    ∃ F : tests00 B q X →ₗ[ℂ] M.height.ac, ∀ f,
      M.orb.almost.classOf (F f) = ε f ∧
      ∃ K : CompactOpenSubgroup M.G, IsBiInvariant K.toSubgroup (F f).val := by
  obtain ⟨s, hs⟩ := M.orb.almost.classOf.exists_rightInverse_of_surjective
    M.orb.almost.kernel.range_mkQ
  exact ⟨s.comp ε, fun f => ⟨DFunLike.congr_fun hs (ε f), (s (ε f)).property.1⟩⟩

theorem epsilonMap : EpsilonMapStatement.{u,v,w,z,t,r} := by
  intro hl hp hd he hg M B Y _ _ p Z _ q X V I IE D θ hout
  let ε := epsilon M B q X V I IE
  have hinj := D.injective_values hd
  have hpatch := D.patched hl hp hout
  have hr : ∀ f, values M V (ε f) = regularDefect M B V I IE f.val := by
    intro f
    obtain ⟨c, h⟩ := hpatch f
    change values M V ((values M V).leftInverse (regularDefect M B V I IE f.val)) = _
    rw [h, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj)]
  refine ⟨fun f i hi => congrFun (hr f) ⟨i, hi⟩, ?_, ?_, ?_, representatives ε⟩
  · intro f x hx
    apply hinj
    exact (funext fun i : V => hx i.val i.property).trans (hr f).symm
  · intro R hR f δ hδ
    exact (D.lift_identity hl he hg hR f (ε f) (hr f) δ hδ).symm
  · refine ⟨M.orb.ofCompact.leftInverse.comp (ε - θ.comp (tests00 B q X).subtype), fun f => ?_⟩
    obtain ⟨c, hc⟩ := hpatch f
    have h := hinj ((hr f).trans hc)
    change ε f = θ f.val + M.orb.ofCompact (M.orb.ofCompact.leftInverse (ε f - θ f.val))
    rw [h, add_sub_cancel_left, LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (ofCompact_injective M))]

end Langlands.Stabilization.Local.Epsilon
