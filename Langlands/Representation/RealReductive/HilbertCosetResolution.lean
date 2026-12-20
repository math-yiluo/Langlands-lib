import Langlands.Representation.RealReductive.ScalarExtensionSum

/-! # Recognizing finite-index induction by a coset projection -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean ContinuousLinearMap
open scoped InnerProductSpace Classical
namespace Langlands.RealReductive.HilbertRepresentation
universe v w i j
variable {G : Type v} [Group G] [TopologicalSpace G]
  {E : Type i} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {δ : HilbertRepresentation.{v,w} G}
set_option maxHeartbeats 1000000

/-- The inclusion and compression of the identity coset. The translates
of their composite along the section resolve the identity. -/
def IsCosetResolution (δ : HilbertRepresentation.{v,w} G) {I : Type j} [Group I] [Fintype I]
    (p : G →* I) (s : I → G) (f : E →L[ℂ] δ.Space) (r : δ.Space →L[ℂ] E) : Prop :=
  (∀ a, p (s a) = a) ∧ (∀ x, r (f x) = x) ∧ (∀ x y, ⟪f x,y⟫_ℂ = ⟪x,r y⟫_ℂ) ∧
    (∀ g, p g ≠ 1 → ∀ x, r (δ.action g (f x)) = 0) ∧
    ∀ y, ∑ a, δ.action (s a) (f (r (δ.action (s a)⁻¹ y))) = y

variable {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
  {s : G ⧸ U → G} {f : E →L[ℂ] δ.Space} {r : δ.Space →L[ℂ] E}
local notation "Q" => G ⧸ U
local notation "p" => QuotientGroup.mk' U
local notation "P" => PiLp 2 (fun _ : Q => E)

private theorem IsCosetResolution.sum_out (h : δ.IsCosetResolution p s f r)
    (hc : ∀ g ∈ U, Commute (f.comp r) (δ.action g)) (y : δ.Space) :
    ∑ a : Q, δ.action a.out⁻¹ (f (r (δ.action a.out y))) = y := by
  let F (a : Q) := quotientConjugate δ.action U (f.comp r) hc a y
  have hF : ∑ a, F a = y := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h.2.2.2.2 y)
    exact congrArg F (h.1 a).symm
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    ((Equiv.sum_comp (Equiv.inv (Q)) F).trans hF)
  change _ = F a⁻¹
  have ha : p a.out⁻¹ = a⁻¹ := (map_inv _ _).trans (congrArg Inv.inv (QuotientGroup.out_eq' a))
  rw [← ha]
  change _ = δ.action a.out⁻¹ (f (r (δ.action (a.out⁻¹)⁻¹ y)))
  rw [inv_inv]

/-- Compression along each chosen representative recovers the induced
model when the embedded space is stable under the inducing subgroup. -/
theorem IsCosetResolution.exists_inductionEquiv (h : δ.IsCosetResolution p s f r)
    (hu : δ.IsUnitary) (π : U →* (E →L[ℂ] E))
    (hf : ∀ u : U, ∀ x, δ.action (u : G) (f x) = f (π u x)) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] P, ∀ g x, e (δ.action g x) = finiteIndexInducedAction U π g (e x) := by
  have hr (u : U) (x : δ.Space) : r (δ.action u x) = π u (r x) := by
    apply ext_inner_left ℂ
    intro z
    rw [← h.2.2.1,← hu (u⁻¹ : U).val,← mul_apply_eq_comp,← map_mul,Subgroup.coe_inv,
      inv_mul_cancel, map_one,one_apply_eq_self]
    rw [← Subgroup.coe_inv,hf,h.2.2.1]
    have he (a b : E) : ⟪π u a,π u b⟫_ℂ = ⟪a,b⟫_ℂ := by
      rw [← h.2.1 (π u b),← h.2.2.1,← hf,← hf,hu,h.2.2.1,h.2.1]
    rw [← he (π u⁻¹ z),← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  have hc (g : G) (hg : g ∈ U) : Commute (f.comp r) (δ.action g) := by
    change f.comp r * δ.action g = δ.action g * f.comp r
    apply ContinuousLinearMap.ext
    intro x
    change f (r (δ.action (⟨g,hg⟩ : U) x)) = δ.action (⟨g,hg⟩ : U) (f (r x))
    rw [hr,hf]
  let F : δ.Space →ₗ[ℂ] P :=
    { toFun := fun x => WithLp.toLp 2 (fun a : Q => r (δ.action a.out x))
      map_add' := fun x y => PiLp.ext fun a => by simp only [map_add,PiLp.add_apply]
      map_smul' := fun k x => PiLp.ext fun a => by simp only [map_smul,PiLp.smul_apply,RingHom.id_apply] }
  have hF (x y : δ.Space) : ⟪F x,F y⟫_ℂ = ⟪x,y⟫_ℂ := by
    calc
      _ = ⟪∑ a : Q, δ.action a.out⁻¹ (f (r (δ.action a.out x))), y⟫_ℂ := by
        rw [PiLp.inner_apply,sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hu a.out (δ.action a.out⁻¹ _),← mul_apply_eq_comp,← map_mul,mul_inv_cancel,
          map_one,one_apply_eq_self,h.2.2.1]
        rfl
      _ = _ := by rw [h.sum_out hc]
  have hs : Function.Surjective (F.isometryOfInner hF) := by
    intro z
    refine ⟨∑ a : Q, δ.action a.out⁻¹ (f (z a)),PiLp.ext fun q => ?_⟩
    change r (δ.action q.out (∑ a : Q, δ.action a.out⁻¹ (f (z a)))) = z q
    rw [map_sum,map_sum,Finset.sum_eq_single q]
    · rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,h.2.1]
    · intro a _ ha
      rw [← mul_apply_eq_comp,← map_mul]
      apply h.2.2.2.1
      rw [map_mul,map_inv,show p q.out = q from QuotientGroup.out_eq' _,
        show p a.out = a from QuotientGroup.out_eq' _]
      exact fun e => ha (mul_inv_eq_one.mp e).symm
    · simp
  refine ⟨LinearIsometryEquiv.ofSurjective _ hs,fun g x => PiLp.ext fun q => ?_⟩
  change r (δ.action q.out (δ.action g x)) = π (finiteIndexInductionCocycle U q g)
    (r (δ.action (q * p g).out x))
  rw [← hr,← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul]
  change _ = r (δ.action (q.out * g * (q * p g).out⁻¹ * (q * p g).out) x)
  rw [inv_mul_cancel_right]

section Scalar
variable {H : Subgroup G} {hU : H ≤ U} {c : U} {b : ℂ}
  {σ : HilbertRepresentation.{v,i} H}

/-- To identify an extension by one additional coset, it suffices to
check equivariance on `H` and the scalar action on the embedded space. -/
theorem IsCosetResolution.scalarExtensionInduction
    {j : σ.Space →L[ℂ] δ.Space} {q : δ.Space →L[ℂ] σ.Space}
    (h : δ.IsCosetResolution p s j q) (hu : δ.IsUnitary)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * c.val)
    (hj : ∀ m : H, ∀ x, δ.action (m : G) (j x) = j (σ.action m x))
    (hc : ∀ x, δ.action (c : G) (j x) = b • j x) :
    IsScalarExtensionInduction hU c b σ δ := by
  let A (g : U) := q.comp ((δ.action g).comp j)
  have ha (g : U) (x : σ.Space) : δ.action g (j x) = j (A g x) := by
    change δ.action g (j x) = j (q (δ.action g (j x)))
    obtain ⟨m,e|e⟩ := hg g
    · rw [e,hj,h.2.1]
    · rw [e,map_mul,mul_apply_eq_comp,hc,map_smul,hj,map_smul,h.2.1,map_smul]
  let π : U →* (σ.Space →L[ℂ] σ.Space) :=
    { toFun := A
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        change q (δ.action ((1 : U) : G) (j x)) = x
        rw [Subgroup.coe_one,map_one,one_apply_eq_self,h.2.1]
      map_mul' := by
        intro g k
        apply ContinuousLinearMap.ext
        intro x
        change q (δ.action ((g * k : U) : G) (j x)) = q (δ.action g (j (A k x)))
        rw [Subgroup.coe_mul,map_mul,mul_apply_eq_comp,ha k] }
  refine ⟨π,?_,?_,h.exists_inductionEquiv hu π ha⟩
  · intro m
    apply ContinuousLinearMap.ext
    intro x
    change q (δ.action (m : G) (j x)) = σ.action m x
    rw [hj,h.2.1]
  · intro x
    change q (δ.action c (j x)) = b • x
    rw [hc,map_smul,h.2.1]
end Scalar

/-- The identity coset in any unitary finite-index induction model gives
a resolution for every choice of section. -/
theorem exists_cosetResolution_of_inductionEquiv [CompleteSpace E]
    (π : U →* (E →L[ℂ] E)) (hu : ∀ u x y, ⟪π u x,π u y⟫_ℂ = ⟪x,y⟫_ℂ)
    (e : δ.Space ≃ₗᵢ[ℂ] P) (he : ∀ g x, e (δ.action g x) = finiteIndexInducedAction U π g (e x))
    (hs : ∀ a, p (s a) = a) :
    ∃ (j : E →L[ℂ] δ.Space) (q : δ.Space →L[ℂ] E), δ.IsCosetResolution p s j q ∧
      (∀ u : U, ∀ x, δ.action (u : G) (j x) = j (π u x)) ∧
      (∀ u : U, ∀ x, q (δ.action (u : G) x) = π u (q x)) := by
  let J := finiteIndexInducedIdentityInclusion U π
  let R := (finiteIndexInducedIdentityEvaluation U π).val
  let j := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp J
  let q := R.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hj (x : E) : e (j x) = J x := e.apply_symm_apply _
  have hq (y : δ.Space) : q y = R (e y) := rfl
  refine ⟨j,q,⟨hs,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x
    rw [hq,hj]
    exact finiteIndexInducedIdentityEvaluation_inclusion U π x
  · intro x y
    rw [← e.inner_map_map,hj,hq,PiLp.inner_apply,Finset.sum_eq_single (1 : Q)]
    · change ⟪finiteIndexInducedIdentityInclusion U π x 1,e y 1⟫_ℂ =
        ⟪x,π (finiteIndexIdentityRepresentative U)⁻¹ (e y 1)⟫_ℂ
      rw [finiteIndexInducedIdentityInclusion_apply,ite_eq_left rfl,
        ← hu (finiteIndexIdentityRepresentative U) x,← mul_apply_eq_comp,← map_mul,
        mul_inv_cancel,map_one,one_apply_eq_self]
    · intro a _ ha
      unfold J
      rw [finiteIndexInducedIdentityInclusion_apply,ite_eq_right ha,inner_zero_left]
    · simp
  · intro g hg x
    rw [hq,he,hj]
    exact finiteIndexInducedIdentityEvaluation_vanish U π g hg x
  · intro y
    apply e.injective
    rw [map_sum]
    simp_rw [he,hj,hq,he]
    exact finiteIndexInduced_sum_section U π s hs (e y)
  · intro u x
    apply e.injective
    rw [he,hj,hj]
    exact finiteIndexInducedIdentityInclusion_intertwines U π u x
  · intro u x
    rw [hq,he,hq]
    exact (finiteIndexInducedIdentityEvaluation U π).property u (e x)

/-- Use any isomorphic finite quotient to label the translates. -/
theorem IsCosetResolution.reindex {I : Type j} [Group I] [Fintype I]
    {t : I → G} {p' : G →* I} (e : (Q) ≃* I) (he : ∀ g, e (p g) = p' g)
    (h : δ.IsCosetResolution p (fun a => t (e a)) f r) : δ.IsCosetResolution p' t f r := by
  refine ⟨?_,h.2.1,h.2.2.1,?_,?_⟩
  · intro a
    obtain ⟨a,rfl⟩ := e.surjective a
    rw [← he,h.1 a]
  · intro g hg
    exact h.2.2.2.1 g fun h' => hg (by rw [← he,h',map_one])
  · intro y
    rw [← Equiv.sum_comp e.toEquiv]
    exact h.2.2.2.2 y

end Langlands.RealReductive.HilbertRepresentation
