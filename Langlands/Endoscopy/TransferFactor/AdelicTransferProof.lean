import Langlands.Endoscopy.TransferFactor.AdelicTransferStatement
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Class summation and global matching for factorizable tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.Endoscopy.Global
open scoped CategoryTheory.MonObj Classical Topology

namespace Langlands.Endoscopy.TransferFactor.Global.Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u w

namespace Classes

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {locus : Set (AdelicGroupPoints F G)} {I : Place F → Type}
  {s : ∀ v, Finset (I v)} {point : ∀ v, I v → PlaceGroupPoints F G v}
  (C : Classes G locus s point)

open AdelicGroupPoints

private theorem ext_index (h : C.LocalGlobal) (x y : C.reps)
    (e : ∀ v, C.index v x = C.index v y) : x = y := by
  apply C.unique x y
  apply h.2
  intro v
  exact ((C.spec v x _).mp (e v)).trans ((C.spec v y _).mp rfl).symm

variable [IsAffine G.X.left]

/-- Choose an adelic representative for any finite change of the local labels. -/
private theorem lift_labels (h : C.LocalGlobal) (x : C.reps)
    (a : ∀ v, ↥(s v)) (he : ∀ᶠ v in cofinite, a v = C.index v x) :
    ∃ y : C.reps, ∀ v, C.index v y = a v := by
  let t := fun v => if a v = C.index v x then atPlace F G v x else point v (a v)
  have ht : ∀ v, IsConj (t v) (point v (a v)) := by
    intro v
    dsimp only [t]
    split
    · exact (C.spec v x _).mp (Eq.symm ‹_›)
    · exact IsConj.refl _
  have ht' : ∀ᶠ v in cofinite, t v = atPlace F G v x :=
    he.mono fun v hv => ite_eq_left hv
  have had := isAdelicFamily_of_eventually_eq F G t x
    (Sum.inr_injective.tendsto_cofinite.eventually ht')
  have hs : ∀ v, IsConj (atPlace F G v (glue F G t had)) (point v (a v)) := by
    intro v
    rw [atPlace_glue]
    exact ht v
  obtain ⟨y, hy, hxy⟩ := C.covers _ (h.1 _ fun v => ⟨a v, hs v⟩)
  refine ⟨⟨y, hy⟩, fun v => (C.spec v _ _).mpr ?_⟩
  exact ((atPlace F G v).toMonoidHom.map_isConj hxy).symm.trans (hs v)

/-- The choices on `T` parametrize the classes agreeing with `x` away from `T`. -/
private theorem embed_labels (h : C.LocalGlobal) (x : C.reps) (T : Finset (Place F)) :
    ∃ E : (∀ v : T, ↥(s v.val)) ↪ C.reps,
      (∀ a (v : T), C.index v.val (E a) = a v) ∧
      (∀ a v, v ∉ T → C.index v (E a) = C.index v x) := by
  let extend := fun (a : ∀ v : T, ↥(s v.val)) v =>
    if hv : v ∈ T then a ⟨v, hv⟩ else C.index v x
  choose y hy using fun a => C.lift_labels h x (extend a)
    (T.eventually_cofinite_notMem.mono fun _ hv => dite_eq_right hv)
  have hon (a) (v : T) : C.index v.val (y a) = a v :=
    (hy a _).trans (dite_eq_left v.property)
  have hinj : Function.Injective y := by
    intro a b e
    funext v
    rw [← hon a v, e, hon b v]
  exact ⟨⟨y, hinj⟩, hon, fun a v hv => (hy a v).trans (dite_eq_right hv)⟩

omit [IsAffine G.X.left] in
private theorem expand (w : ∀ v, I v → ℂ) (x : C.reps) (T : Finset (Place F))
    (hu : ∀ v, v ∉ T → ∀ j : ↥(s v), j ≠ C.index v x → w v j = 0)
    (E : (∀ v : T, ↥(s v.val)) ↪ C.reps)
    (hon : ∀ a (v : T), C.index v.val (E a) = a v)
    (hoff : ∀ a v, v ∉ T → C.index v (E a) = C.index v x)
    (U : Finset (Place F)) (hU : T ⊆ U) :
    (∏ v ∈ U, ∑ j ∈ s v, w v j) = ∑ a, ∏ v ∈ U, w v (C.index v (E a)) := by
  have hT : (∏ v ∈ T, ∑ j ∈ s v, w v j) = ∑ a, ∏ v ∈ T, w v (C.index v (E a)) := by
    have e := Fintype.prod_sum (fun (v : T) (j : ↥(s v.val)) => w v.val j.val)
    simp only [Finset.sum_coe_sort] at e
    rw [← Finset.prod_coe_sort T]
    refine e.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hon a v]
  rw [← Finset.prod_sdiff hU, hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_sdiff hU (f := fun v => w v (C.index v (E a)))]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvT := (Finset.mem_sdiff.mp hv).2
  rw [hoff a v hvT]
  refine Finset.sum_eq_single_of_mem _ (C.index v x).property fun j hj hne => ?_
  exact hu v hvT ⟨j, hj⟩ (fun e => hne (congrArg Subtype.val e))

/-- Expand the product of local class sums. Only finitely many classes can
contribute, even when the individual products need a limit. -/
theorem euler (h : C.LocalGlobal) (w : ∀ v, I v → ℂ) (u : C.UnitSupport w)
    (z : C.reps → ℂ) (hp : ∀ y : C.reps, HasProd (fun v => w v (C.index v y)) (z y)) :
    z.HasFiniteSupport ∧ HasProd (fun v => ∑ j ∈ s v, w v j) (∑ᶠ y, z y) := by
  obtain ⟨x, hx⟩ := u
  let T := (eventually_cofinite.mp hx).toFinset
  have hu : ∀ v, v ∉ T → ∀ j : ↥(s v), j ≠ C.index v x → w v j = 0 := by
    intro v hv
    exact of_not_not fun e => hv ((eventually_cofinite.mp hx).mem_toFinset.mpr e)
  obtain ⟨E, hon, hoff⟩ := C.embed_labels h x T
  have hs : Function.support z ⊆ (Finset.univ.map E : Finset C.reps) := by
    intro y hy
    let a := fun v : T => C.index v.val y
    refine Finset.mem_map.mpr ⟨a, Finset.mem_univ _, C.ext_index h _ _ fun v => ?_⟩
    by_cases hv : v ∈ T
    · exact hon a ⟨v, hv⟩
    rw [hoff a v hv]
    by_contra hne
    exact hy ((hp y).unique (hasProd_zero_of_exists_eq_zero
      ⟨v, hu v hv _ (Ne.symm hne)⟩))
  refine ⟨(Finset.univ.map E).finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset z hs, Finset.sum_map]
  change Tendsto (fun U : Finset (Place F) => ∏ v ∈ U, ∑ j ∈ s v, w v j)
    atTop (𝓝 (∑ a, z (E a)))
  have ht : Tendsto (fun U : Finset (Place F) => ∑ a, ∏ v ∈ U, w v (C.index v (E a)))
      atTop (𝓝 (∑ a, z (E a))) :=
    tendsto_finsetSum _ fun a _ => hp (E a)
  exact ht.congr' ((eventually_ge_atTop T).mono fun U hU =>
    (C.expand w x T hu E hon hoff U hU).symm)

end Classes

private theorem finite_hasProd {J : Type} {d : J → ℂ} {z : ℂ}
    (h : HasFiniteProduct d z) : HasProd d z := by
  rw [← h.2, finprod_eq_prod d h.1]
  exact hasProd_prod_of_ne_finset_one fun i hi =>
    of_not_not fun e => hi (h.1.mem_toFinset.mpr e)

/-- Global matching in the classical normalization of Langlands–Shelstad §6.1. -/
theorem matching : MatchingStatement.{u,w} := by
  intro F _ _ G G₀ H _ _ _ _ _ _ _ W _ _ Wv _ _ p E γH A B a b M S arch _goodG goodH
    f g c e m n q C D Δ t source target weighted rhs lhs _rational localS fl prod full
    hC hD uC uD oC oD
  have localAll : ∀ v, M.LocalMatch v (f.factor v) (t.factor v) := by
    intro v
    by_cases hv : v ∈ S
    · have eq : t.factor v = g v hv := dite_eq_left hv
      rw [eq]
      exact localS v hv
    rcases v with w | r
    · exact (hv (arch w)).elim
    · exact fl r hv _ _ (f.unit _ hv) (t.unit _ hv)
  refine ⟨localAll, ?_, ?_⟩
  · exact M.family.matches_includeAt (V := ⟨blocks S, le_rfl⟩)
      (M.matchesAt_pure arch (f := f.factor) (g := t.factor) fun v _ => localAll v)
  have uw : C.UnitSupport weighted := by
    obtain ⟨x, hx⟩ := uC
    refine ⟨x, hx.mono fun v hv j hj => ?_⟩
    exact mul_eq_zero_of_right _ (hv j hj)
  have pw (x : C.reps) : HasProd (fun v => weighted v (C.index v x)) (rhs x) := by
    have hd := finite_hasProd (prod x (C.mem x.property))
    refine (hd.mul (oC x).2).congr_fun fun v => ?_
    rw [full v _ (C.index v x) ((C.spec v x _).mp rfl)]
  obtain ⟨sf, hp⟩ := C.euler hC weighted uw rhs pw
  obtain ⟨tf, hq⟩ := D.euler hD target uD lhs (fun y => (oD y).2)
  have hs : HasProd (fun v => (b.atPlace v).classical (q v).val (t.factor v))
      (∑ᶠ y, lhs y) := by
    refine hq.congr_fun fun v => ?_
    rw [LocalTestData.StableInputs.classical, LocalTestData.Measures.stableClassical,
      LinearMap.sum_apply]
  exact ⟨sf, tf, hp, hs, hs.unique (hp.congr_fun fun v => localAll v (q v))⟩

end Langlands.Endoscopy.TransferFactor.Global.Adelic
