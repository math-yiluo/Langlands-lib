import Langlands.Stabilization.Ordinary.LiftInfinity

/-! # Realizing geometric Hecke tests by ordinary transfer tensors -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary.RationalTest Set Filter Topology
open GeometricTests HeckePeriods Langlands.RestrictedTensor
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.Stabilization.Ordinary.RealizedTests

open LocalLabels
attribute [local instance] Component.pointTopology component_group partTopology domainTopology

namespace Lift

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {V : Finset (Place F)}
  {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
  {Lv : TransferLevels G} {K : ArchCompact Z V} {j : G.Indices V}

/-- Restrict to the height domain on one component, extending by zero elsewhere. -/
def restrict (Z : GlobalCentralTorus G) (j : G.Indices V) :
    (G.ComponentPoints V j → ℂ) →ₗ[ℂ] (Z.Domain V → ℂ) :=
  LinearMap.pi fun y => if h : y.1 = j then LinearMap.proj (h ▸ y.2.val : G.ComponentPoints V j) else 0

@[simp] theorem restrict_self (g : G.ComponentPoints V j → ℂ) (y : Z.domain V j) :
    restrict Z j g ⟨j,y⟩ = g y.val := by simp [restrict]

theorem restrict_other (g : G.ComponentPoints V j → ℂ) {l : G.Indices V} (h : l ≠ j)
    (y : Z.domain V l) : restrict Z j g ⟨l,y⟩ = 0 := by simp [restrict,h]

private theorem label_injective (Lv : TransferLevels G) (ζ : Z.Character) :
    Function.Injective (fun j : G.Indices V => label ha j Lv ζ) := by
  intro r t he
  obtain ⟨i,rfl⟩ := G.onto V r
  obtain ⟨k,rfl⟩ := G.onto V t
  apply congrArg (G.indices V)
  let W : Finset (Place F) := Finset.univ.image Sum.inl
  apply G.oneToOne W (fun w => Finset.mem_image_of_mem _ (Finset.mem_univ w))
  funext v
  obtain ⟨v,hv⟩ := v
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
  exact congrFun he w

variable {g : G.ComponentPoints V j → ℂ}

private theorem cell_tensor (L : Level j g) (he : Central ζ j g) (x : G.ComponentPoints V j)
    (hx : g x ≠ 0) (ht : (fun a => g (fill ha j x a)) ∈
      (Lv.tests ζ).infinite.componentTests (label ha j Lv ζ)) :
    restrict Z j ((cell (Z.embedAt V j) (Subgroup.pi univ L.H) x).indicator g) ∈
      LinearMap.range ((ofLevels Lv ζ).geometric ha Z) := by
  let U := Subgroup.pi univ L.H
  let A := cell (Z.embedAt V j) U x
  let lab := label ha j Lv ζ
  let u : (Lv.tests ζ).infinite.Test := Function.update 0 lab ⟨_,ht⟩
  choose t h1 hs using fun p h => L.local_test he Lv p h x hx
  let q : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val
    | ⟨none,_⟩ => u
    | ⟨some p,h⟩ => t p ((some_mem_blocks V p).mp h)
  let T := PiTensorProduct.tprod ℂ q
  let c := ofLevels Lv ζ
  let eval := fun y : G.ComponentPoints V j => c.pointEval ha j y T
  let val := fun (y : G.ComponentPoints V j) (p : ↥V.toRight) =>
    let h := Finset.mem_toRight.mp p.property
    (Lv.tests ζ (.inr p.val)).eval (j ⟨.inr p.val,h⟩) (y ⟨.inr p.val,h⟩) (t p.val h)
  have formula (y : G.ComponentPoints V j) :
      eval y = g (fill ha j x (arch ha j y)) * ∏ p : ↥V.toRight, val y p := by
    unfold eval T
    rw [pointEval_tprod,prod_blocks]
    change (u lab).val (arch ha j y) * (∏ p : ↥V.toRight, val y p) = _
    unfold u
    rw [Function.update_self]
  have coset (k : G.ComponentPoints V j) (hk : k ∈ U) : eval (x * k) = g (x * k) := by
    have hv (p : ↥V.toRight) : val (x * k) p = 1 :=
      h1 p.val (Finset.mem_toRight.mp p.property) _ (hk _ (mem_univ _))
    rw [formula,Finset.prod_eq_one (fun p _ => hv p),mul_one]
    symm
    apply L.right
    · exact fun _ _ => rfl
    · intro p hp
      let v : V := ⟨.inr p,hp⟩
      change (x v)⁻¹ * (x v * k v) ∈ L.H v
      rw [inv_mul_cancel_left]
      exact hk v (mem_univ _)
  have support (y : G.ComponentPoints V j) (hy : eval y ≠ 0) : y ∈ A := by
    rw [formula] at hy
    have hv (p : FinitePlace F) (h : Sum.inr p ∈ V) :
        let v : V := ⟨.inr p,h⟩
        let d : (Lv.tests ζ (.inr p)).Z →* Factor j v := (Lv.tests ζ (.inr p)).embed (j v)
        ∃ z, (x v)⁻¹ * (d z * y v) ∈ L.H v := by
      intro v d
      obtain ⟨z,k,hk,hz⟩ := hs p h (y ⟨.inr p,h⟩)
        ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy))
          ⟨p,Finset.mem_toRight.mpr h⟩ (Finset.mem_univ _))
      let k' : Factor j v := k
      change d z * y v = x v * k' at hz
      exact ⟨z,by rw [hz,inv_mul_cancel_left]; exact hk⟩
    choose z hz using hv
    let w : Z.Points V
      | ⟨.inl _,_⟩ => 1
      | ⟨.inr p,h⟩ => z p h
    refine ⟨w,x⁻¹ * (Z.embedAt V j w * y),?_,(mul_inv_cancel_left _ _).symm⟩
    intro v _
    change (x⁻¹ * (Z.embedAt V j w * y)) v ∈ L.H v
    rcases v with ⟨a|p,h⟩
    · rw [L.arch]; exact Subgroup.mem_top _
    · exact hz p h
  have same (y : G.ComponentPoints V j) : eval y = A.indicator g y := by
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]
      obtain ⟨z,k,hk,hz⟩ := h
      apply mul_left_cancel₀ (inv_ne_zero (Units.ne_zero (ζ.onPlaces V z)))
      change _ * (ofLevels Lv ζ).pointEval ha j y T = _
      rw [← pointEval_central ha Lv ζ j y z T,← he z y,hz]
      exact coset k hk
    · rw [indicator_of_notMem h]
      exact not_ne_iff.mp (mt (support y) h)
  refine ⟨T,?_⟩
  funext y
  obtain ⟨l,y⟩ := y
  by_cases h : l = j
  · subst l
    rw [restrict_self]
    exact same _
  · unfold T
    rw [restrict_other _ h,geometric_tprod,prod_blocks]
    have hn : label ha l Lv ζ ≠ lab := (label_injective ha Lv ζ).ne h
    have h0 : c.block ha l y.val ⟨none,none_mem_blocks V⟩ (q ⟨none,none_mem_blocks V⟩) = 0 := by
      change (u (label ha l Lv ζ)).val (arch ha l y.val) = 0
      unfold u
      rw [Function.update_of_ne hn]
      rfl
    rw [h0,zero_mul]

private theorem tensor (L : Level j g) (he : Central ζ j g)
    (C : Set (G.ComponentPoints V j)) (hc : IsCompact C)
    (hs : ∀ x, g x ≠ 0 → ∃ z, Z.embedAt V j z * x ∈ C)
    (ht : ∀ x, (fun a => g (fill ha j x a)) ∈ (Lv.tests ζ).infinite.componentTests (label ha j Lv ζ)) :
    restrict Z j g ∈ LinearMap.range ((ofLevels Lv ζ).geometric ha Z) := by
  let W := (LinearMap.range ((ofLevels Lv ζ).geometric ha Z)).comap (restrict Z j)
  let U := Subgroup.pi univ L.H
  have ho : IsOpen (U : Set (G.ComponentPoints V j)) :=
    isOpen_set_pi finite_univ fun v _ => L.op v
  change g ∈ W
  apply mem_of_cells (Z.embedAt V j) g C hc hs U ho
  intro y
  by_cases h : ∃ x ∈ cell (Z.embedAt V j) U y, g x ≠ 0
  · obtain ⟨x,hm,hx⟩ := h
    rw [← cell_eq (Z.embedAt V j) U hm]
    exact cell_tensor ha L he x hx (ht x)
  · have hz : (cell (Z.embedAt V j) U y).indicator g = 0 := by
      funext x
      by_cases hm : x ∈ cell (Z.embedAt V j) U y
      · rw [indicator_of_mem hm]; exact not_ne_iff.mp (fun hx => h ⟨x,hm,hx⟩)
      · exact indicator_of_notMem hm _
    rw [hz]
    exact W.zero_mem

variable (hZ : ∀ l z, Z.embedAt V l z ∈ Z.domain V l)

private theorem component (hK : ArchCompatible ha Lv K) {f : Z.Domain V → ℂ}
    (hf : f ∈ (hecke ζ V ha hZ K).space) (j : G.Indices V) :
    restrict Z j (fun x => if h : x ∈ Z.domain V j then f ⟨j,⟨x,h⟩⟩ else 0) ∈
      LinearMap.range ((ofLevels Lv ζ).geometric ha Z) := by
  obtain ⟨he,hm,⟨C,hc,hs⟩,hk⟩ := hf
  let e := (Z.embedAt V j).codRestrict (Z.domain V j) (hZ j)
  let t : Z.domain V j → ℂ := fun x => f ⟨j,x⟩
  have hc' : IsCompact (Sigma.mk j ⁻¹' C) :=
    (Topology.IsClosedEmbedding.sigmaMk (i := j) (σ := fun l => ↥(Z.domain V l))).isCompact_preimage hc
  have hs' (x : Z.domain V j) (hx : t x ≠ 0) : ∃ z, e z * x ∈ Sigma.mk j ⁻¹' C := by
    obtain ⟨⟨l,y⟩,hy,z,h⟩ := hs ⟨j,x⟩ (subset_closure (show (⟨j,x⟩ : Z.Domain V) ∈ Function.support f from hx))
    have hj : j = l := congrArg Sigma.fst h
    subst l
    have hxy : x.val = Z.embedAt V j z * y.val := sigma_mk_injective h
    have eq : e z⁻¹ * x = y := by
      have eq' : x = e z * y := Subtype.ext hxy
      rw [eq',map_inv,inv_mul_cancel_left]
    exact ⟨z⁻¹,by rw [eq]; exact hy⟩
  obtain ⟨S⟩ := exists_split Z j ha
  obtain ⟨b⟩ := S.hasCut
  let g := b.extend t
  have hg : Central ζ j g := by
    intro z x
    have eq := b.translate t (e z) 1 x
    simp only [Subgroup.coe_one,mul_one] at eq
    change b.extend t ((e z).val * x) = _ * b.extend t x
    rw [eq]
    change b.b (S.h x).toAdd * f ⟨j,e z * S.retract x⟩ =
      _ * (b.b (S.h x).toAdd * f ⟨j,S.retract x⟩)
    exact (congrArg (b.b (S.h x).toAdd * ·) (he j (S.retract x) z)).trans
      (mul_left_comm _ _ _)
  obtain ⟨D,hd,hd'⟩ := b.compact_mod e t _ hc' hs'
  obtain ⟨L⟩ := hasLevel b hm g rfl hg D hd hd'
  have h := tensor ha L hg D hd hd' (joint_test ha b hm hK hk hg rfl D hd hd')
  have eq : restrict Z j (fun x => if h : x ∈ Z.domain V j then f ⟨j,⟨x,h⟩⟩ else 0) =
      restrict Z j g := by
    funext y
    obtain ⟨l,y⟩ := y
    by_cases hlj : l = j
    · subst l
      rw [restrict_self,restrict_self,dite_eq_left y.property]
      exact (b.extend_coe t y).symm
    · rw [restrict_other _ hlj,restrict_other _ hlj]
  exact eq.symm ▸ h

end Lift

/-- Every geometric Hecke test is the restriction of an ordinary transfer tensor,
with the infinite places kept together. -/
theorem lift (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F) (Z : GlobalCentralTorus G)
    (ζ : Z.Character) (Lv : TransferLevels G) (V : Finset (Place F)) : LiftStatement F G Z ζ Lv V := by
  intro ha hZ K hK f hf
  let : Finite G.Index := G.finite
  let : Finite (G.Indices V) := Finite.of_surjective _ (G.onto V)
  let := Fintype.ofFinite (G.Indices V)
  let u := fun j => Lift.restrict Z j (fun x => if h : x ∈ Z.domain V j then f ⟨j,⟨x,h⟩⟩ else 0)
  have eq : f = ∑ j, u j := by
    funext y
    obtain ⟨j,y⟩ := y
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [u,y.property]
    intro l _ hl
    exact Lift.restrict_other _ (Ne.symm hl) _
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Lift.component ha hZ hK hf j

end Langlands.Stabilization.Ordinary.RealizedTests
