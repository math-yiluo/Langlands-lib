import Langlands.Covering.KazhdanPatterson.KPTraceCompactSmoothing

/-! # Products and transport of finite translate symmetries -/

noncomputable section
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G : Type} [Group G] [TopologicalSpace G] {f : G → ℂ}

/-- Existence of compact symmetry data for a single function. -/
def HasCompactSymmetry (f : G → ℂ) : Prop :=
  ∃ (τ : G ≃ₜ G) (K D P : Subgroup G) (A : Set G) (_ : Fintype D),
    KPTraceCompactSymmetry f τ K D P A

namespace HasCompactSymmetry

theorem smoothing [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (h : HasCompactSymmetry f)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (hf : Integrable f μ) :
    KPTraceSmoothing μ f := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := h
  exact hs.smoothing μ hf

theorem const_mul (h : HasCompactSymmetry f) (c : ℂ) :
    HasCompactSymmetry (fun x => c * f x) := by
  obtain ⟨τ,K,D,P,A,i,hs⟩ := h
  refine ⟨τ,K,D,P,A,i,hs.reverse,hs.involutive,fun x => congrArg (c * ·) (hs.fixed x),
    fun x hx => hs.support x (right_ne_zero_of_mul hx), hs.factor,hs.le,hs.diagonal,hs.pos,
    hs.symm,hs.inv,fun k hk x => congrArg (c * ·) (hs.central k hk x),?_⟩
  intro k hk
  obtain ⟨t,ht,he⟩ := hs.expansion k hk
  refine ⟨t, fun x => ?_,he⟩
  rw [ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem comp {H : Type} [Group H] [TopologicalSpace H] (h : HasCompactSymmetry f)
    (e : H ≃ₜ* G) : HasCompactSymmetry (fun x => f (e x)) := by
  obtain ⟨τ,K,D,P,A,i,hs⟩ := h
  let p := e.toMulEquiv.toMonoidHom
  let σ := (e.toHomeomorph.trans τ).trans e.symm.toHomeomorph
  have hσ (x : H) : e (σ x) = τ (e x) := e.apply_symm_apply _
  let r : D.comap p ≃* D :=
    { toFun := fun d => ⟨e d.val,d.property⟩
      invFun := fun d => ⟨e.symm d.val,show e _ ∈ D by rw [e.apply_symm_apply]; exact d.property⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := fun d => Subtype.ext (e.apply_symm_apply d.val)
      map_mul' := fun d a => Subtype.ext (map_mul e d.val a.val) }
  let := Fintype.ofEquiv D r.symm.toEquiv
  refine ⟨σ,K.comap p,D.comap p,P.comap p,e ⁻¹' A,inferInstance,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    apply e.injective
    rw [hσ, map_mul, hs.reverse, map_mul, hσ, hσ]
  · intro x
    apply e.injective
    rw [hσ,hσ,hs.involutive (e x)]
  · intro x
    rw [hσ,hs.fixed]
  · exact fun x hx => hs.support _ hx
  · intro g
    obtain ⟨k,hk,a,ha,l,hl,hg,hp⟩ := hs.factor (e g)
    refine ⟨e.symm k,show e _ ∈ K by rwa [e.apply_symm_apply],e.symm a,
      show e _ ∈ A by rwa [e.apply_symm_apply],e.symm l,show e _ ∈ K by rwa [e.apply_symm_apply],?_,?_⟩
    · apply e.injective
      rw [map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,hg]
    · intro h
      change e _ ∈ P
      rw [map_mul,e.apply_symm_apply,e.apply_symm_apply]
      exact hp h
  · exact fun _ hd => hs.le hd
  · intro a ha d
    apply e.injective
    rw [map_mul,map_mul]
    exact hs.diagonal (e a) ha (r d)
  · exact fun _ ha => hs.pos ha
  · intro a ha
    apply e.injective
    rw [hσ,hs.symm _ ha]
  · intro k hk
    apply e.injective
    rw [hσ,hs.inv (e k) hk,map_inv]
  · intro k hk x
    rw [map_mul,map_mul,hs.central (e k) hk]
  · intro k hk
    obtain ⟨t,ht,he⟩ := hs.expansion (e k) hk
    refine ⟨fun d => t (r d),fun x => ?_,?_⟩
    · rw [map_mul,map_inv,ht,← Equiv.sum_comp r.toEquiv]
      exact Finset.sum_congr rfl fun d _ => by rw [map_mul,map_inv]; rfl
    · intro hp d hd
      obtain ⟨a,ha⟩ := he hp (r d) hd
      refine ⟨r.symm a,r.injective ?_⟩
      rw [map_inv,map_mul,map_mul,map_inv,r.apply_symm_apply,ha]

section Product
variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
  {F : ∀ i, X i → ℂ}
local notation "Πₛ" => (Subgroup.pi (f := X) Set.univ)

private def factors (D : ∀ i, Subgroup (X i)) : Πₛ D ≃ (∀ i, D i) where
  toFun d i := ⟨d.val i,d.property i trivial⟩
  invFun a := ⟨fun i => (a i).val,fun i _ => (a i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod (h : ∀ i, HasCompactSymmetry (F i)) :
    HasCompactSymmetry (fun x : ∀ i, X i => ∏ i, F i (x i)) := by
  classical
  choose τ K D P A inst hs using h
  let : ∀ i, Fintype (D i) := inst
  let r := factors D
  let := Fintype.ofEquiv (∀ i, D i) r.symm
  refine ⟨Homeomorph.piCongrRight τ, Πₛ K, Πₛ D, Πₛ P, Set.pi Set.univ A, inferInstance,
    fun x y => funext (fun i => (hs i).reverse _ _),fun x => funext (fun i => (hs i).involutive _),
    fun x => Finset.prod_congr rfl (fun i _ => (hs i).fixed _),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx i _ => (hs i).support _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))
  · intro g
    choose k hk a ha l hl he hp using fun i => (hs i).factor (g i)
    exact ⟨k,fun i _ => hk i,a,fun i _ => ha i,l,fun i _ => hl i,funext he,
      fun hg i hi => hp i (hg i hi)⟩
  · exact fun _ hd i hi => (hs i).le (hd i hi)
  · exact fun a ha d => funext fun i => (hs i).diagonal _ (ha i trivial) (r d i)
  · exact fun _ ha i hi => (hs i).pos (ha i hi)
  · exact fun a ha => funext fun i => (hs i).symm _ (ha i trivial)
  · exact fun k hk => funext fun i => (hs i).inv _ (hk i trivial)
  · exact fun k hk x => Finset.prod_congr rfl (fun i _ => (hs i).central _ (hk i trivial) (x i))
  · intro k hk
    choose t ht he using fun i => (hs i).expansion (k i) (hk i trivial)
    refine ⟨fun d => ∏ i, t i (r d i),fun x => ?_,?_⟩
    · change (∏ i, F i ((k i)⁻¹ * x i)) = _
      simp_rw [ht]
      rw [Fintype.prod_sum, ← Equiv.sum_comp r]
      exact Finset.sum_congr rfl fun d _ => by rw [Finset.prod_mul_distrib]; rfl
    · intro hp d hd
      choose a ha using fun i => he i (hp i trivial) (r d i)
        (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i))
      exact ⟨r.symm a, Subtype.ext (funext fun i => congrArg Subtype.val (ha i))⟩

end Product
end HasCompactSymmetry
end Langlands.KazhdanPatterson
