import Langlands.Stabilization.Global.HeckeIndividualFactors
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation

/-! # Assembling the local intertwiners by orthogonal projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe z t

namespace IndividualFactors

variable {A : Type} [Group A] [TopologicalSpace A] {M : HaarData A}
  {Q : Submodule ℂ (A → ℂ)} {R : TestAction.{z} M Q}

private theorem cyclic (hir : IsTopologicallyIrreducible R.π) (x y : R.V) (hy : y ≠ 0)
    (h : ∀ g, inner ℂ x (R.π g y) = 0) : x = 0 := by
  let W : Submodule ℂ R.V :=
    { carrier := {a | ∀ g, inner ℂ x (R.π g a) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb g
        rw [map_add, inner_add_right, ha g, hb g, add_zero]
      smul_mem' := by
        intro c a ha g
        rw [map_smul, inner_smul_right, ha g, mul_zero] }
  have hc : IsClosed (W : Set R.V) := by
    change IsClosed {a | ∀ g, inner ℂ x (R.π g a) = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const.inner (R.π g).continuous)
      continuous_const
  have hi (g : A) (a : R.V) (ha : a ∈ W) : R.π g a ∈ W := by
    intro k
    change inner ℂ x ((R.π k * R.π g) a) = 0
    rw [← map_mul]
    exact ha _
  rcases hir.2 W hc hi with hbot | htop
  · have hy' : y ∈ W := h
    rw [hbot, Submodule.mem_bot] at hy'
    exact (hy hy').elim
  have hx : x ∈ W := htop.symm ▸ Submodule.mem_top
  have h' := hx (1 : A)
  rw [map_one] at h'
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp h'

section OneFactor

variable {G : Type} [Group G] [TopologicalSpace G] {m : HaarData G}
  {q : Submodule ℂ (G → ℂ)} (P : TestAction.{t} m q) (i : G →* A)

private theorem translate (T : boundedIntertwiners P.π (R.π.comp i)) (c : A)
    (hc : ∀ k, Commute c (i k)) :
    (R.π c).comp T.val ∈ boundedIntertwiners P.π (R.π.comp i) := by
  intro k x
  change R.π c (T.val (P.π k x)) = R.π (i k) (R.π c (T.val x))
  rw [T.property k x]
  exact DFunLike.congr_fun ((hc k).map R.π).eq (T.val x)

private theorem addFactor (hir : IsTopologicallyIrreducible R.π) (hr : R.PreservesInner)
    (hp : IsTopologicallyIrreducible P.π) (hu : P.PreservesInner)
    (hd : ∀ g, ∃ c : A, (∀ k, Commute c (i k)) ∧ ∃ k, g = c * i k)
    (hocc : ∃ T : P.V →L[ℂ] R.V, T ≠ 0 ∧ ∀ g x, T (P.π g x) = R.π (i g) (T x))
    (y : R.V) (hy : y ≠ 0) :
    ∃ L : R.V →L[ℂ] (P.V →L[ℂ] R.V), (∃ u, L y u ≠ 0) ∧
      (∀ g x v, R.π (i g) (L x v) = L x (P.π g v)) ∧
      ∀ c : A, (∀ k, Commute c (i k)) → ∀ x v, R.π c (L x v) = L (R.π c x) v := by
  let σ := R.π.comp i
  let D := boundedIntertwiners P.π σ
  let : CompleteSpace D := (isClosed_boundedIntertwiners P.π σ).completeSpace_coe
  have hscalar (Z : boundedIntertwiners P.π P.π) : ∃ c : ℂ, Z.val = c • ContinuousLinearMap.id ℂ P.V := by
    apply exists_eq_scalar_of_unitary_commute P.π hu hp
    intro g
    change Z.val * P.π g = P.π g * Z.val
    exact ContinuousLinearMap.ext (Z.property g)
  let eval (w : P.V) (hw : ‖w‖ = 1) : D →ₗᵢ[ℂ] R.V :=
    boundedIntertwinerEvaluationIsometry P.π σ hu (fun g => hr (i g)) hscalar w hw
  obtain ⟨T,hT,hi⟩ := hocc
  let T' : D := ⟨T,hi⟩
  have : Nontrivial P.V := hp.1
  obtain ⟨a,ha⟩ := exists_ne (0 : P.V)
  obtain ⟨w,hw⟩ : ∃ w : P.V, ‖w‖ = 1 := ⟨_, norm_smul_inv_norm (𝕜 := ℂ) ha⟩
  have ht : T w ≠ 0 := by
    intro hh
    have he : eval w hw T' = eval w hw 0 := hh
    exact hT (congrArg Subtype.val ((eval w hw).injective he))
  obtain ⟨g,hg⟩ : ∃ g, inner ℂ y (R.π g (T w)) ≠ 0 := by
    by_contra! hn
    exact hy (cyclic hir y _ ht hn)
  obtain ⟨c,hc,k,rfl⟩ := hd g
  let u := P.π k w
  have hu' : ‖u‖ = 1 := by
    have he : inner ℂ u u = 1 := (hu k w w).trans (inner_self_eq_one_of_norm_eq_one hw)
    have hn := congrArg norm he
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, norm_one] at hn
    nlinarith [norm_nonneg u]
  let J := eval u hu'
  let E := LinearMap.range J.toLinearMap
  let : CompleteSpace E := J.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  let lift : R.V →L[ℂ] D := J.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    E.orthogonalProjectionOnto
  have project (x : R.V) : J (lift x) = E.starProjection x :=
    congrArg Subtype.val (J.equivRange.apply_symm_apply (E.orthogonalProjectionOnto x))
  have mem (b : A) (hb : ∀ k, Commute b (i k)) (x : R.V) (hx : x ∈ E) : R.π b x ∈ E := by
    obtain ⟨S,rfl⟩ := hx
    exact ⟨⟨_, translate (R := R) P i S b hb⟩, rfl⟩
  refine ⟨D.subtypeL.comp lift, ⟨u, ?_⟩, fun g x v => ((lift x).property g v).symm, ?_⟩
  · change J (lift y) ≠ 0
    rw [project]
    have hm : R.π (c * i k) (T w) ∈ E := by
      rw [map_mul]
      apply mem c hc
      exact ⟨T', hi k w⟩
    intro hz
    have h := E.starProjection_inner_eq_zero y _ hm
    rw [hz, sub_zero] at h
    exact hg h
  intro b hb x v
  let S : D := ⟨_, translate (R := R) P i (lift x) b hb⟩
  have eq : lift (R.π b x) = S := by
    apply J.injective
    refine (project _).trans ?_
    change E.starProjection (R.π b x) = R.π b (J (lift x))
    rw [project]
    apply E.eq_starProjection_of_mem_of_inner_eq_zero (mem b hb _ (E.orthogonalProjectionOnto x).property)
    intro z hz
    have hz' := mem b⁻¹ (fun k => (hb k).inv_left) z hz
    have he : R.π b (R.π b⁻¹ z) = z := by
      change (R.π b * R.π b⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← map_sub, ← he, hr]
    exact E.starProjection_inner_eq_zero _ _ hz'
  change R.π b ((lift x).val v) = (lift (R.π b x)).val v
  rw [eq]
  rfl

end OneFactor

variable {S : Type} [Fintype S] [dS : DecidableEq S] {H : S → Type} [∀ v, Group (H v)]
  [∀ v, TopologicalSpace (H v)] {N : ∀ v, HaarData (H v)} {D : ∀ v, Submodule ℂ (H v → ℂ)}
  (P : ∀ v, TestAction.{t} (N v) (D v)) (i : (∀ v, H v) →* A) (U : Set A)

open Function

omit [TopologicalSpace A] [Fintype S] [∀ v, TopologicalSpace (H v)] in
private theorem disjoint (v : S) (h : ∀ v, H v) (he : h v = 1) (g : H v) :
    Commute (i h) (i (Pi.mulSingle v g)) := by
  apply Commute.map _ i
  change h * Pi.mulSingle v g = Pi.mulSingle v g * h
  funext w
  by_cases hw : w = v
  · subst w; simp [he]
  simp [Pi.mulSingle_eq_of_ne hw]

omit [TopologicalSpace A] [Fintype S] [∀ v, TopologicalSpace (H v)] in
private theorem remove (v : S) (h : ∀ v, H v) :
    i h = i (Pi.mulSingle v (h v)) * i (update h v 1) := by
  rw [← map_mul]
  congr 1
  funext w
  by_cases hw : w = v
  · subst w; simp
  simp [Pi.mulSingle_eq_of_ne hw, update_of_ne hw]

private structure Partial (R : TestAction.{z} M Q) (s : Finset S)
    (T : (∀ v, (P v).V) → R.V) : Prop where
  nonzero : ∃ a, T a ≠ 0
  cont : Continuous T
  agree : ∀ a b, (∀ v ∈ s, a v = b v) → T a = T b
  linear : ∀ a, ∀ v ∈ s, ∃ L : (P v).V →L[ℂ] R.V, ∀ x, T (update a v x) = L x
  fixed : ∀ a, R.Fixed U (T a)
  action : ∀ h : ∀ v, H v, (∀ v ∉ s, h v = 1) → ∀ a,
    R.π (i h) (T a) = T (fun v => (P v).π (h v) (a v))

omit [Fintype S] in
private theorem build (hir : IsTopologicallyIrreducible R.π) (hr : R.PreservesInner)
    (hp : ∀ v, IsTopologicallyIrreducible (P v).π) (hu : ∀ v, (P v).PreservesInner)
    (hd : ∀ g, ∃ c : A, (∀ h, Commute c (i h)) ∧ ∃ h, g = c * i h)
    (hc : ∀ c ∈ U, ∀ h, Commute c (i h))
    (hf : ∃ x : R.V, x ≠ 0 ∧ R.Fixed U x) (hocc : R.OccursSeparately P i) (s : Finset S) :
    ∃ T, Partial P i U R s T := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hx'⟩ := hf
    refine ⟨fun _ => x, ⟨0,hx⟩, continuous_const, fun _ _ _ => rfl,
      fun _ v hv => (Finset.notMem_empty v hv).elim, fun _ => hx', ?_⟩
    intro h he a
    have eq : h = 1 := funext fun w => he w (Finset.notMem_empty _)
    rw [eq, map_one, map_one]; rfl
  | @insert v s hv ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨a,ha⟩ := hT.nonzero
    let j := i.comp (MonoidHom.mulSingle H v)
    have hdec (g : A) : ∃ c : A, (∀ k, Commute c (j k)) ∧ ∃ k, g = c * j k := by
      obtain ⟨c,hc',h,rfl⟩ := hd g
      have hcom := disjoint i v (update h v 1) (update_self _ _ _)
      refine ⟨c * i (update h v 1), fun k => (hc' _).mul_left (hcom k), h v, ?_⟩
      rw [remove i v h, ← (hcom (h v)).eq, ← mul_assoc]
      rfl
    obtain ⟨L,⟨u,hu'⟩,hL,hcomm⟩ := addFactor (P v) j hir hr (hp v) (hu v) hdec (hocc v) (T a) ha
    have he (b : ∀ v, (P v).V) (x : (P v).V) : T (update b v x) = T b :=
      hT.agree _ _ fun w hw => update_of_ne (fun e : w = v => hv (e ▸ hw)) _ _
    refine ⟨fun b => L (T b) (b v), ⟨update a v u, ?_⟩,
      (L.continuous.comp hT.cont).clm_apply (continuous_apply v), ?_, ?_, ?_, ?_⟩
    · rw [he, update_self]
      exact hu'
    · intro b c heq
      rw [hT.agree b c (fun w hw => heq w (Finset.mem_insert_of_mem hw)),
        heq v (Finset.mem_insert_self _ _)]
    · intro b w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨L (T b), fun x => by rw [he, update_self]⟩
      obtain ⟨M',hM⟩ := hT.linear b w hw'
      refine ⟨(ContinuousLinearMap.apply ℂ R.V (b v)).comp (L.comp M'), ?_⟩
      intro x
      rw [hM, update_of_ne (show v ≠ w from fun e => hv (e.symm ▸ hw'))]
      rfl
    · intro b c hcu
      rw [hcomm c (fun _ => hc c hcu _), hT.fixed b c hcu]
    · intro h hh b
      let r := update h v 1
      have hr' : ∀ w ∉ s, r w = 1 := by
        intro w hw
        by_cases hne : w = v
        · subst w; exact update_self _ _ _
        rw [show r w = h w from update_of_ne hne _ _]
        exact hh w (by simp [hne,hw])
      have ht : T (fun w => (P w).π (r w) (b w)) = T (fun w => (P w).π (h w) (b w)) := by
        apply hT.agree
        intro w hw
        rw [show r w = h w from update_of_ne (fun e : w = v => hv (e ▸ hw)) _ _]
      rw [remove i v h, map_mul]
      change R.π (j (h v)) (R.π (i r) (L (T b) (b v))) = _
      rw [hcomm _ (disjoint i v r (hr' v hv)), hT.action r hr', ht, hL]


private theorem finish (T : (∀ v, (P v).V) → R.V) (hT : Partial P i U R Finset.univ T) :
    R.OccursAt P U i := by
  have hdec (d : DecidableEq S) : d = dS := Subsingleton.elim _ _
  let f : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V :=
    { toFun := T
      cont := hT.cont
      map_update_add' := by
        intro d a v x y
        have hd := hdec d
        subst d
        obtain ⟨L,hL⟩ := hT.linear a v (Finset.mem_univ _)
        rw [hL, hL, hL, map_add]
      map_update_smul' := by
        intro d a v c x
        have hd := hdec d
        subst d
        obtain ⟨L,hL⟩ := hT.linear a v (Finset.mem_univ _)
        rw [hL, hL, map_smul] }
  refine ⟨f, ?_, hT.fixed, fun h => hT.action h (by simp)⟩
  intro eq
  obtain ⟨a,ha⟩ := hT.nonzero
  exact ha (congrArg (fun t : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V => t a) eq)

end IndividualFactors

open IndividualFactors in
theorem heckeIndividualFactors : HeckeIndividualFactorsStatement.{z,t} := by
  intro F _ _ G _ D τ S B M Q R H _ _ N L P e i hir hr hp hu hf hocc
  let j : (∀ v, H v) →* AdelicGroupPoints F G :=
    (finiteSetInsertionHom F G S).comp e.symm.toMonoidHom
  have hc (c : AdelicGroupPoints F G) (h : c ∈ awayKernel F G S) (b : ∀ v, H v) :
      Commute c (j b) := (commute_finiteSetInsertion F G S (e.symm b) ⟨c,h⟩).symm
  have hd (g : AdelicGroupPoints F G) :
      ∃ c, (∀ h, Commute c (j h)) ∧ ∃ h, g = c * j h := by
    obtain ⟨⟨a,c⟩, rfl⟩ := (finiteSetDecomposition F G S).surjective g
    refine ⟨c.val,hc _ c.property,e a,?_⟩
    change finiteSetInsertion F G S a * c.val = c.val * finiteSetInsertion F G S (e.symm (e a))
    rw [e.symm_apply_apply]
    exact (commute_finiteSetInsertion F G S a c).eq
  obtain ⟨T,hT⟩ := build P j B.outsideUnits hir hr hp hu hd (fun c h => hc c h.1) hf hocc Finset.univ
  exact finish P j B.outsideUnits T hT

end Langlands.Stabilization.Global
