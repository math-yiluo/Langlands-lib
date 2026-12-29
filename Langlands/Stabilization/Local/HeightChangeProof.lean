import Langlands.Stabilization.Local.HeightChange

/-! # Transport of almost compact test classes and compatible evaluations -/

noncomputable section
namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm HeightChart

universe u v w v' z t
variable (M : LeviChart.{u,v,w}) {A : Type v'} [AddCommGroup A] (e : M.A ≃+ A)

private theorem cut_eq (a : M.A) (f : M.G → ℂ) :
    (M.reindex e).height.cut (point (e a)) f = M.height.cut (point a) f := by
  funext g
  change point (e a) (e M.height.origin + e (M.height.linear (Additive.ofMul g))) * f g =
    point a (M.height.origin + M.height.linear (Additive.ofMul g)) * f g
  rw [← map_add]
  unfold point
  split_ifs with he h h
  · rfl
  · exact False.elim (h (e.injective he))
  · exact False.elim (he (congrArg e h))
  · rfl

private theorem ac_eq : M.height.ac = (M.reindex e).height.ac := by
  apply Submodule.ext
  intro f
  constructor
  · intro h
    refine ⟨h.1, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [cut_eq]
    exact h.2 a
  · intro h
    refine ⟨h.1, fun a => ?_⟩
    rw [← cut_eq M e]
    exact h.2 (e a)

private theorem exists_change (hq : QuotientStatement.{u,w}) : Nonempty (HeightChange M e) := by
  let N := M.reindex e
  let T : M.height.ac ≃ₗ[ℂ] N.height.ac := LinearEquiv.ofEq _ _ (ac_eq M e)
  have slice_eq (f : M.height.ac) (a : M.A) :
      N.height.slice (e a) (T f) = M.height.slice a f :=
    Subtype.ext (cut_eq M e a f.val)
  have orb_eq (f : M.height.ac) (i : M.Index) :
      N.orb.almost.orbital i (T f) = M.orb.almost.orbital i f :=
    congrArg (M.orb.value i) (slice_eq f (M.orb.ht i))
  let S := M.orb.almost.kernel.mapQ N.orb.almost.kernel T.toLinearMap (by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    erw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    intro i
    change N.orb.almost.orbital i (T f) = 0
    exact (orb_eq f i).trans (hf i))
  have ev (i : M.Index) (x : M.orb.almost.Q) :
      N.orb.almost.eval i (S x) = M.orb.almost.eval i x := by
    obtain ⟨f, rfl⟩ := M.orb.almost.kernel.mkQ_surjective x
    exact orb_eq f i
  have bij : Function.Bijective S := by
    constructor
    · intro x y h
      apply (hq M.orb.almost).2
      intro i
      rw [← ev, ← ev, h]
    · intro y
      obtain ⟨g, rfl⟩ := N.orb.almost.kernel.mkQ_surjective y
      obtain ⟨f, rfl⟩ := T.surjective g
      exact ⟨M.orb.almost.classOf f, rfl⟩
  refine ⟨⟨T, fun _ => rfl, LinearEquiv.ofBijective S bij, fun _ => rfl, ev, ?_, ?_⟩⟩
  · intro x
    obtain ⟨f, rfl⟩ := M.orb.compact.kernel.mkQ_surjective x
    rfl
  · intro a x
    obtain ⟨f, rfl⟩ := M.orb.almost.kernel.mkQ_surjective x
    exact congrArg M.orb.compact.classOf (slice_eq f a)

theorem heightChange : HeightChangeStatement.{u,v,w,v',z,t} := by
  intro hq M A _ e
  refine ⟨exists_change M e hq, ?_⟩
  intro T B Y _ p Z _ q X V I IE P θ ε h
  obtain ⟨reg, uniq, geom, ⟨c, hc⟩, F, hF⟩ := h
  refine ⟨fun f i hi => (T.eval i (ε f)).trans (reg f i hi), ?_, ?_, ⟨c, ?_⟩,
    T.test.toLinearMap.comp F, ?_⟩
  · intro f x hx
    obtain ⟨x, rfl⟩ := T.classes.surjective x
    apply congrArg T.classes
    exact uniq f x (fun i hi => (T.eval i x).symm.trans (hx i hi))
  · intro R hr f δ hδ
    let R' := T.classes.toLinearMap.dualMap.comp R
    have hr' : P.IsEvaluation R' := by
      intro y τ hτ
      apply LinearMap.ext
      intro x
      change R τ (T.classes x) = τ (M.orb.component (P.height y) x)
      rw [hr y τ hτ]
      exact congrArg τ (T.component (P.height y) x)
    exact geom R' hr' f δ hδ
  · intro f
    change T.classes (ε f) = T.classes (θ f.val) + _
    rw [hc, map_add, T.compact]
    rfl
  · intro f
    obtain ⟨hclass, K, hk⟩ := hF f
    refine ⟨(T.classOf (F f)).symm.trans (congrArg T.classes hclass), K, ?_⟩
    change HarishChandraSchwartz.IsBiInvariant K.toSubgroup (T.test (F f)).val
    rw [T.val]
    exact hk

end Langlands.Stabilization.Local.Epsilon
