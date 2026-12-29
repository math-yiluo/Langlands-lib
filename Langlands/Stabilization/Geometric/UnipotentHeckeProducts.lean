import Langlands.Stabilization.Geometric.UnipotentHeckePeriods
import Langlands.Stabilization.Geometric.UnipotentInsertedHecke

/-! # Generation of finite Hecke tests by inserted products -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Filter Set
open Langlands.Stabilization.Geometric Langlands.Stabilization.Geometric.PlaceProjection
open Langlands.Stabilization.Geometric.HeckePeriods
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.LocalTestData

attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {p : FinitePlace F}
    (A : LocalTestData (Sum.inr p : Place F)) (i : A.I) (K : Subgroup (A.C i).points)
    (hk : IsCompact (K : Set (A.C i).points))

/-- Change the level on one component of a finite local test datum. -/
def withLevel (hk : IsCompact (K : Set (A.C i).points)) : LocalTestData (Sum.inr p : Place F) :=
  { A with
    K := Function.update A.K i K
    compact := by
      intro j
      by_cases h : j = i
      · subst j; rw [Function.update_self]; exact hk
      · rw [Function.update_of_ne h]; exact A.compact j
    maximal := by rintro ⟨w,h⟩; cases h }

include hk in
theorem shifted_level (ho : IsOpen (K : Set (A.C i).points)) (hle : K ≤ A.K i)
    (ha : A.OpenLevel) (hu : A.Unramified) (x : (A.C i).points) :
    ∃ t : A.Test, (∀ k ∈ K, A.eval i (x * k) t = 1) ∧
      ∀ y, A.eval i y t ≠ 0 → ∃ z, x⁻¹ * (A.embed i z * y) ∈ K := by
  let B := A.withLevel i K hk
  have he : B.K i = K := Function.update_self _ _ _
  have hob : B.OpenLevel := by
    intro j
    refine ⟨?_,(ha j).2⟩
    by_cases hj : j = i
    · subst j; rw [he]; exact ho
    · change IsOpen (Function.update A.K i K j : Set (A.C j).points)
      rw [Function.update_of_ne hj]; exact (ha j).1
  have hub : B.Unramified := by
    intro j z hz
    apply hu j z
    by_cases hj : j = i
    · subst j; rw [he] at hz; exact hle hz
    · change A.embed j z ∈ Function.update A.K i K j at hz
      rwa [Function.update_of_ne hj] at hz
  let g : A.Test := B.unitTest hub hob
  have hg : (∀ k ∈ B.K i, A.eval i k g = 1) ∧
      ∀ y, A.eval i y g ≠ 0 → ∃ z, A.embed i z * y ∈ B.K i :=
    B.isUnitTest_unitTest hub hob i
  let := (ha i).2
  let f : A.componentTests i := ⟨fun y => A.eval i (x⁻¹ * y) g,by
    refine ⟨?_,?_,(fun k => x * k) '' (K : Set (A.C i).points),hk.image (continuous_const.mul continuous_id),?_⟩
    · have h : IsLocallyConstant (g i).val := (g i).property.1
      exact h.comp_continuous (continuous_const.mul continuous_id)
    · intro z y
      dsimp only
      rw [← mul_assoc,← (A.central i z x⁻¹).eq,mul_assoc]
      exact A.eval_central g i z _
    · intro y hy
      obtain ⟨z,hz⟩ := hg.2 _ hy
      rw [he] at hz
      exact ⟨z,_,hz,by
        dsimp only
        rw [← mul_assoc,← (A.central i z x).eq,mul_assoc,mul_inv_cancel_left]⟩⟩
  let t : A.Test := Function.update 0 i f
  have ht (y) : A.eval i y t = A.eval i (x⁻¹ * y) g := by
    change (Function.update (0 : A.Test) i f i).val y = _
    rw [Function.update_self]
  refine ⟨t,fun k h => ?_,fun y h => ?_⟩
  · rw [ht,inv_mul_cancel_left]
    exact hg.1 _ (by rwa [he])
  · rw [ht] at h
    obtain ⟨z,hz⟩ := hg.2 _ h
    rw [he] at hz
    exact ⟨z,by rw [← mul_assoc,← (A.central i z x⁻¹).eq,mul_assoc]; exact hz⟩

end Langlands.Endoscopy.Global.LocalTestData

namespace Langlands.Stabilization.Ordinary.RealizedTests.LocalLabels

open Langlands.TraceFormula.Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {W : Finset (Place F)} (L : TransferLevels G) (ζ : Z.Character)
    (hw : ∀ w, Sum.inl w ∉ W) (hg : ∀ p, Sum.inr p ∈ W → (L.tests ζ).Good p)

include hw hg in
private theorem coset_product (j : G.Indices W) (K : ∀ v : W, Subgroup ((G.localGroup v.val).component (j v)).points)
    (hk : ∀ v, IsOpen (K v : Set ((G.localGroup v.val).component (j v)).points) ∧
      IsCompact (K v : Set ((G.localGroup v.val).component (j v)).points) ∧ K v ≤ L.K v.val (j v))
    (x : G.ComponentPoints W j) :
    ∃ a, (∀ k ∈ Subgroup.pi univ K, (ofLevels L ζ).inserted a W ⟨j,x * k⟩ = 1) ∧
      ∀ y, (ofLevels L ζ).inserted a W ⟨j,y⟩ ≠ 0 → y ∈ cell (Z.embedAt W j) (Subgroup.pi univ K) x := by
  have pick (p : FinitePlace F) (hp : Sum.inr p ∈ W) :=
    let v : W := ⟨_,hp⟩
    ((L.tests ζ) (.inr p)).shifted_level (j v) (K v) (hk v).2.1 (hk v).1 (hk v).2.2
      (hg p hp).openLevel (hg p hp).unramified (x v)
  let a : ∀ b, (L.tests ζ).Local b
    | none => 0
    | some p => if hp : Sum.inr p ∈ W then (pick p hp).choose else 0
  have ht (v : ↥W) :
      (∀ k ∈ K v, (ofLevels L ζ).insertedValue a v.val (j v) (x v * k) = 1) ∧
      ∀ y, (ofLevels L ζ).insertedValue a v.val (j v) y ≠ 0 →
        ∃ z, (x v)⁻¹ * (GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed (j v)) z * y) ∈ K v := by
    rcases v with ⟨w | p,hp⟩
    · exact absurd hp (hw w)
    · simp only [insertedValue,a,dite_eq_left hp]
      exact (pick p hp).choose_spec
  refine ⟨a,fun k h => Finset.prod_eq_one fun v _ => (ht v).1 _ (h v (mem_univ _)),?_⟩
  intro y hy
  choose z hz using fun v => (ht v).2 (y v) (fun h => hy (Finset.prod_eq_zero (Finset.mem_univ v) h))
  exact ⟨z,x⁻¹ * (Z.embedAt W j z * y),fun v _ => hz v,by rw [mul_inv_cancel_left]⟩

include hw hg in
theorem insertedHecke_eq : insertedHecke L ζ W = finiteHecke ζ W := by
  refine le_antisymm (insertedHecke_le L ζ hw) ?_
  intro f hf
  obtain ⟨he,hl,C,hc,hs⟩ := hf
  obtain ⟨i⟩ := G.nonempty
  let j := G.indices W i
  have hj (r : G.Indices W) : r = j := by
    funext v
    rcases v with ⟨w | p,hp⟩
    · exact absurd hp (hw w)
    · exact (hg p hp).single.elim _ _
  let R : (G.Points W → ℂ) →ₗ[ℂ] (G.ComponentPoints W j → ℂ) :=
    { toFun := fun g x => g ⟨j,x⟩,map_add' := by intros; rfl,map_smul' := by intros; rfl }
  have hR : Function.Injective R := by
    intro g t h
    funext x
    obtain ⟨r,x⟩ := x
    obtain rfl := hj r
    exact congrFun h x
  have hc' : IsCompact (Sigma.mk j ⁻¹' C) := Topology.IsClosedEmbedding.sigmaMk.isCompact_preimage hc
  have hs' (x : G.ComponentPoints W j) (hx : R f x ≠ 0) : ∃ z, Z.embedAt W j z * x ∈ Sigma.mk j ⁻¹' C :=
    hs ⟨j,x⟩ (subset_closure (show (⟨j,x⟩ : G.Points W) ∈ Function.support f from hx))
  have hp := isOpen_periods (Z.embedAt W j) (ζ.onPlaces W) (R f) (fun z x => he j x z) _ hc' hs'
    (hl.comp_continuous continuous_sigmaMk)
  let K (v : W) := axis (periods (R f)) v (L.K v.val (j v))
  have hk (v : W) : IsOpen (K v : Set ((G.localGroup v.val).component (j v)).points) ∧
      IsCompact (K v : Set ((G.localGroup v.val).component (j v)).points) ∧ K v ≤ L.K v.val (j v) := by
    have ho : IsOpen (L.K v.val (j v) : Set ((G.localGroup v.val).component (j v)).points) := by
      rcases v with ⟨w | p,hv⟩
      · exact absurd hv (hw w)
      · exact ((hg p hv).openLevel _).1
    have ht := axis_topology hp v ho (L.compact _ _)
    exact ⟨ht.1,ht.2,inf_le_left⟩
  have ho : IsOpen (Subgroup.pi univ K : Set (G.ComponentPoints W j)) :=
    isOpen_set_pi finite_univ fun v _ => (hk v).1
  suffices h : R f ∈ (insertedHecke L ζ W).map R by
    obtain ⟨g,hm,eg⟩ := h
    rwa [← hR eg]
  apply mem_of_cells (Z.embedAt W j) (R f) _ hc' hs' (Subgroup.pi univ K) ho
  intro x
  obtain ⟨a,ha,hb⟩ := coset_product L ζ hw hg j K hk x
  let g := (ofLevels L ζ).inserted a W
  have hm : g ∈ insertedHecke L ζ W := Submodule.subset_span ⟨a,rfl⟩
  have eg := (inserted_mem L ζ hw a).1 j
  refine ⟨R f x • g,Submodule.smul_mem _ _ hm,?_⟩
  funext y
  change R f x * g ⟨j,y⟩ = _
  by_cases h : y ∈ cell (Z.embedAt W j) (Subgroup.pi univ K) x
  · rw [indicator_of_mem h]
    obtain ⟨z,k,hk',e⟩ := h
    have hp' : R f (x * k) = R f x := axis_product (periods (R f)) (fun v => L.K v.val (j v))
      k (fun v => hk' v (mem_univ _)) x
    have ef : R f (Z.embedAt W j z * y) = (ζ.onPlaces W z : ℂ)⁻¹ * R f y := he j y z
    have et : g ⟨j,Z.embedAt W j z * y⟩ = (ζ.onPlaces W z : ℂ)⁻¹ * g ⟨j,y⟩ := eg y z
    rw [e,hp'] at ef
    rw [e,show g ⟨j,x * k⟩ = 1 from ha k hk'] at et
    rw [ef,mul_comm _ (R f y),mul_assoc,← et,mul_one]
  · rw [indicator_of_notMem h,show g ⟨j,y⟩ = 0 from not_ne_iff.mp (mt (hb y) h),mul_zero]

end Langlands.Stabilization.Ordinary.RealizedTests.LocalLabels
