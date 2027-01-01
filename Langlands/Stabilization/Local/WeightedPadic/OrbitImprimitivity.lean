import Langlands.Representation.Induction.InducingRepresentationRecovery
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Smooth imprimitivity over a compact quotient by a closed subgroup -/

noncomputable section
open Classical Topology Filter
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells

universe u
variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- A clopen subset pulled back from the left coset space. -/
structure Patch (P : Subgroup G) where
  s : Set G
  clopen : IsClopen s
  left : ∀ p : P, ∀ x : G, p.val * x ∈ s ↔ x ∈ s

namespace Patch
variable {P : Subgroup G}

def all (P : Subgroup G) : Patch P := ⟨Set.univ, isClopen_univ, by simp⟩
def inter (S T : Patch P) : Patch P := ⟨S.s ∩ T.s, S.clopen.inter T.clopen, by
  intro p x; simp only [Set.mem_inter_iff, S.left, T.left]⟩
def union (S T : Patch P) : Patch P := ⟨S.s ∪ T.s, S.clopen.union T.clopen, by
  intro p x; simp only [Set.mem_union, S.left, T.left]⟩
def right (S : Patch P) (g : G) : Patch P :=
  ⟨(· * g) ⁻¹' S.s, S.clopen.preimage (continuous_id.mul_const g), by
    intro p x; simp only [Set.mem_preimage, mul_assoc, S.left]⟩

omit [NonarchimedeanGroup G] in
theorem ext (S T : Patch P) (h : S.s = T.s) : S = T := by cases S; cases T; congr

end Patch

/-- A covariant action of clopen indicators, with a compact set of representatives. -/
structure Cuts (P : Subgroup G) (ρ : Representation ℂ G V) where
  compact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ (p : P) (k : G), k ∈ K ∧ x = p.val * k
  cut : Patch P → Module.End ℂ V
  empty : ∀ S, S.s = ∅ → ∀ v, cut S v = 0
  full : ∀ v, cut (Patch.all P) v = v
  meet : ∀ S T v, cut (S.inter T) v = cut S (cut T v)
  join : ∀ S T v, cut (S.union T) v = cut S v + cut T v - cut S (cut T v)
  move : ∀ S g v, cut (S.right g) (ρ g v) = ρ g (cut S v)

namespace Cuts
variable {P : Subgroup G} {ρ : Representation ℂ G V} (D : Cuts P ρ)

/-- Vectors vanishing near the identity coset. -/
def away : Submodule ℂ V where
  carrier := {v | ∃ S : Patch P, 1 ∈ S.s ∧ D.cut S v = 0}
  zero_mem' := ⟨Patch.all P, Set.mem_univ _, map_zero _⟩
  add_mem' := by
    rintro v w ⟨S, hS, hs⟩ ⟨T, hT, ht⟩
    refine ⟨S.inter T, ⟨hS, hT⟩, ?_⟩
    have hh : S.inter T = T.inter S := Patch.ext _ _ (Set.inter_comm _ _)
    rw [map_add, D.meet S T w, ht, map_zero, hh, D.meet, hs, map_zero, add_zero]
  smul_mem' := by
    rintro c v ⟨S, hS, hs⟩
    exact ⟨S, hS, by rw [map_smul, hs, smul_zero]⟩

abbrev Fiber := V ⧸ D.away
abbrev ev : V →ₗ[ℂ] D.Fiber := D.away.mkQ

theorem ev_zero (v : V) : D.ev v = 0 ↔ ∃ S : Patch P, 1 ∈ S.s ∧ D.cut S v = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem ev_surjective : Function.Surjective D.ev := D.away.mkQ_surjective

/-- The unnormalized action of the stabilizer on the fiber. -/
def act : Representation ℂ P D.Fiber where
  toFun p := D.away.mapQ D.away (ρ p.val) (by
    rintro v ⟨S, hS, hs⟩
    refine ⟨S.right p.val, ?_, by rw [D.move, hs, map_zero]⟩
    change 1 * p.val ∈ S.s
    simpa using (S.left p 1).mpr hS)
  map_one' := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := D.ev_surjective w
    change D.ev (ρ (1 : G) v) = D.ev v
    rw [map_one, Module.End.one_apply]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := D.ev_surjective w
    change D.ev (ρ (a.val * b.val) v) = D.ev (ρ a.val (ρ b.val v))
    rw [map_mul, Module.End.mul_apply]

theorem act_ev (p : P) (v : V) : D.act p (D.ev v) = D.ev (ρ p.val v) := rfl

theorem section_mul (v : V) (p : P) (g : G) :
    D.ev (ρ (p.val * g) v) = D.act p (D.ev (ρ g v)) := by
  rw [map_mul, Module.End.mul_apply, D.act_ev]

theorem separates (v w : V) (h : ∀ g, D.ev (ρ g v) = D.ev (ρ g w)) : v = w := by
  obtain ⟨K, hK, hc⟩ := D.compact
  let H (s : Set G) := ∃ S : Patch P, s ⊆ S.s ∧ D.cut S (v-w) = 0
  have localH (x : G) : ∃ S : Patch P, x ∈ S.s ∧ D.cut S (v-w) = 0 := by
    have hv : D.ev (ρ x (v-w)) = 0 := by rw [map_sub, map_sub, h, sub_self]
    obtain ⟨S, hS, hs⟩ := (D.ev_zero _).mp hv
    refine ⟨S.right x⁻¹, ?_, ?_⟩
    · change x * x⁻¹ ∈ S.s
      rwa [mul_inv_cancel]
    · simpa only [ρ.inv_self_apply, hs, map_zero] using D.move S x⁻¹ (ρ x (v-w))
  have hH : H K := by
    apply hK.induction_on (p := H)
    · obtain ⟨S, -, hs⟩ := localH 1
      exact ⟨S, Set.empty_subset _, hs⟩
    · rintro s t hst ⟨S, ht, hs⟩
      exact ⟨S, hst.trans ht, hs⟩
    · rintro s t ⟨S, hS, hs⟩ ⟨T, hT, ht⟩
      exact ⟨S.union T, Set.union_subset_union hS hT, by rw [D.join, hs, ht, map_zero, add_zero, sub_zero]⟩
    · intro x _
      obtain ⟨S, hS, hs⟩ := localH x
      exact ⟨S.s, mem_nhdsWithin_of_mem_nhds (S.clopen.isOpen.mem_nhds hS), S, Set.Subset.rfl, hs⟩
  obtain ⟨S, hS, hs⟩ := hH
  have eq : S = Patch.all P := by
    apply Patch.ext
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p, k, hk, rfl⟩ := hc x
    exact (S.left p k).mpr (hS hk)
  rw [eq, D.full] at hs
  exact sub_eq_zero.mp hs

private theorem localize (S : Patch P) (x : G) (v : V) :
    D.ev (ρ x (D.cut S v)) = if x ∈ S.s then D.ev (ρ x v) else 0 := by
  rw [← D.move]
  split
  · next hx =>
    apply sub_eq_zero.mp
    rw [← map_sub, D.ev_zero]
    refine ⟨S.right x, ?_, ?_⟩
    · simpa only [Patch.right, Set.mem_preimage, one_mul] using hx
    · rw [map_sub, ← D.meet, Patch.ext ((S.right x).inter (S.right x)) (S.right x) (Set.inter_self _), sub_self]
  · next hx =>
    rw [D.ev_zero]
    let T : Patch P := ⟨(S.right x).sᶜ, (S.right x).clopen.compl, by
      intro p y; exact not_congr ((S.right x).left p y)⟩
    refine ⟨T, ?_, ?_⟩
    · change 1 * x ∉ S.s
      rwa [one_mul]
    · rw [← D.meet, D.empty _ (Set.compl_inter_self _)]

theorem lifts (hρ : IsSmooth ρ) (f : G → D.Fiber) (hf : IsLocallyConstant f)
    (hc : ∀ (p : P) g, f (p.val * g) = D.act p (f g)) :
    ∃ v : V, ∀ g, D.ev (ρ g v) = f g := by
  obtain ⟨K, hK, cover⟩ := D.compact
  have hp (v : V) : ∃ S : Patch P, ∀ x, x ∈ S.s ↔ D.ev (ρ x v) = f x := by
    have hl : IsLocallyConstant (fun x => D.ev (ρ x v)) := by
      obtain ⟨J, hJ⟩ := hρ v
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro x
      refine ⟨(fun k => x * k) '' (J : Set G), isOpenMap_mul_left x _ J.isOpen,
        ⟨1, J.one_mem, mul_one x⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      rw [map_mul, Module.End.mul_apply, show ρ k v = v from hJ ⟨k,hk⟩]
    refine ⟨⟨{x | D.ev (ρ x v) = f x}, ?_, ?_⟩, fun x => Iff.rfl⟩
    · simpa only [Pi.sub_apply, sub_eq_zero] using (hl.sub hf).isClopen_fiber 0
    · intro p x
      simp only [Set.mem_ofPred_eq, D.section_mul, hc]
      exact (Function.LeftInverse.injective (D.act.inv_self_apply p)).eq_iff
  have ht : ∃ v, ∀ x ∈ K, D.ev (ρ x v) = f x := by
    apply hK.induction_on (p := fun s => ∃ v, ∀ x ∈ s, D.ev (ρ x v) = f x)
    · exact ⟨0, by simp⟩
    · rintro s t hst ⟨v, hv⟩
      exact ⟨v, fun x hx => hv x (hst hx)⟩
    · rintro s t ⟨v, hv⟩ ⟨w, hw⟩
      obtain ⟨S, hS⟩ := hp v
      refine ⟨w + D.cut S (v-w), fun x hx => ?_⟩
      rw [map_add, map_add, D.localize, map_sub, map_sub]
      split
      · next h => rw [add_sub_cancel, (hS x).mp h]
      · next h => rw [add_zero, hw x (hx.resolve_left (fun hy => h ((hS x).mpr (hv x hy))))]
    · intro x _
      obtain ⟨w, hw⟩ := D.ev_surjective (f x)
      obtain ⟨S, hS⟩ := hp (ρ x⁻¹ w)
      have hx : x ∈ S.s := (hS x).mpr (by rw [ρ.self_inv_apply, hw])
      exact ⟨S.s, mem_nhdsWithin_of_mem_nhds (S.clopen.isOpen.mem_nhds hx), _, fun y => (hS y).mp⟩
  obtain ⟨v, hv⟩ := ht
  refine ⟨v, fun x => ?_⟩
  obtain ⟨p, k, hk, rfl⟩ := cover x
  rw [D.section_mul, hv k hk, hc]

theorem admissible [WeaklyLocallyCompactSpace G]
    (hρ : IsAdmissible ρ) : IsAdmissible D.act := by
  apply Induction.isAdmissible_of_smoothInduced
  · intro w
    obtain ⟨v, rfl⟩ := D.ev_surjective w
    obtain ⟨J, hj⟩ := hρ.1 v
    refine ⟨OpenSubgroup.comap P.subtype continuous_subtype_val J, fun p => ?_⟩
    exact congrArg D.ev (show ρ p.val.val v = v from hj ⟨_, p.property⟩)
  refine ⟨Induction.smoothInduced_smooth _ _, fun J => ?_⟩
  let Y := fixedVectors (Induction.smoothInduced P D.act) J.toSubgroup
  let Z := fixedVectors ρ J.toSubgroup
  have : Module.Finite ℂ Z := hρ.2 J
  have hl (f : Y) : ∃ v : Z, ∀ g, D.ev (ρ g v.val) = Induction.eval P D.act f.val g := by
    have hc : IsLocallyConstant (Induction.eval P D.act f.val) := by
      obtain ⟨K, hK⟩ := f.val.property
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro x
      refine ⟨(fun k => x * k) '' (K : Set G), isOpenMap_mul_left x _ K.isOpen,
        ⟨1, K.one_mem, mul_one x⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      exact congrArg (fun t : Induction.EquivariantFunctions P D.act => t.1 x) (hK ⟨k, hk⟩)
    obtain ⟨v, hv⟩ := D.lifts hρ.1 _ hc f.val.val.property
    refine ⟨⟨v, fun j => ?_⟩, hv⟩
    change ρ j.val v = v
    apply D.separates
    intro x
    rw [← Module.End.mul_apply, ← map_mul, hv, hv]
    exact congrArg (fun s => Induction.eval P D.act s x) (f.property j)
  choose l h using hl
  let a : Y →ₗ[ℂ] Z := {
    toFun := l
    map_add' := by
      intro f g
      apply Subtype.ext
      apply D.separates
      intro x
      simp only [h, Submodule.coe_add, map_add]
      rfl
    map_smul' := by
      intro c f
      apply Subtype.ext
      apply D.separates
      intro x
      simp only [h, Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul]
      rfl }
  apply Module.Finite.of_injective a
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (h f x).symm.trans ((congrArg (fun v : Z => D.ev (ρ x v.val)) hfg).trans (h g x))

end Cuts
end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
