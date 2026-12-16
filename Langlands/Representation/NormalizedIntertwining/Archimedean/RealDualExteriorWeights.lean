import Langlands.Representation.NormalizedIntertwining.Archimedean.RealFunctionalSpectrum
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealShiftedWedgeModule

/-! # Exterior weights detected by a triangular functional -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.RealReductive
open Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open scoped TensorProduct
open Module (Dual)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n r : ℕ} {f : Fin r → Fin n}

private theorem zero_monomial (hf : ¬Function.Injective f) : monomial f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,he,hne⟩ := hf
  exact AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti ℂ r)
    (fun k => Pi.single (f k) 1) (by rw [he]) hne

private theorem replace_index (hf : Function.Injective f) (j : Fin r) (a : Fin n) :
    wedgeAction n r a (f j) (monomial f) = monomial (Function.update f j a) := by
  rw [wedgeAction,monomial,exteriorPowerDerivation_apply_ιMulti,Finset.sum_eq_single j]
  · rw [unit_single,ite_eq_left rfl,monomial]
    congr 1
    funext k
    by_cases h : k = j
    · subst k; simp
    · simp only [Function.update_of_ne h]
  · intro k _ hkj
    rw [unit_single,ite_eq_right (fun h => hkj (hf h.symm)),AlternatingMap.map_update_zero]
  · simp

private def indexSum (f : Fin r → Fin n) := ∑ i, (f i).val

private theorem update_lt (f : Fin r → Fin n) (j : Fin r) (a : Fin n) (ha : a < f j) :
    indexSum (Function.update f j a) < indexSum f := by
  apply Finset.sum_lt_sum _ ⟨j,Finset.mem_univ _,by rw [Function.update_self]; exact ha⟩
  intro k _
  by_cases hk : k = j
  · subst k; rw [Function.update_self]; exact ha.le
  · rw [Function.update_of_ne hk]

private theorem update_inj (hf : Function.Injective f) (j : Fin r) {b : Fin n}
    (hb : ¬ ∃ i, f i = b) : Function.Injective (Function.update f j b) := by
  intro i k he
  by_cases hi : i = j <;> by_cases hk : k = j
  · exact hi.trans hk.symm
  · rw [hi,Function.update_self,Function.update_of_ne hk] at he
    exact (hb ⟨k,he.symm⟩).elim
  · rw [hk,Function.update_self,Function.update_of_ne hi] at he
    exact (hb ⟨i,he⟩).elim
  · rw [Function.update_of_ne hi,Function.update_of_ne hk] at he
    exact hf he

/-- Subtract one from each selected coordinate after adding the trace twist. -/
def exteriorShift (lam : Fin n → ℂ) (c : ℂ) (f : Fin r → Fin n) (i : Fin n) : ℂ :=
  lam i + c - if ∃ j, f j = i then 1 else 0

variable (X : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (r : ℕ) (c : ℂ)

abbrev wedgeTensor := X.tensorProduct (shiftedWedgePair n r c)
  (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)

/-- Evaluate the first factor against a functional and the second at an exterior vector. -/
def wedgeSlice (p : Dual ℂ X.Space) : Wedge n r →ₗ[ℂ] Dual ℂ (X.Space ⊗[ℂ] Dual ℂ (Wedge n r)) :=
  (pairTensor X.Space (Wedge n r)).comp (TensorProduct.mk ℂ _ _ p)

local notation "Y" => wedgeTensor X r c

variable (p : Dual ℂ X.Space)

theorem wedgeSlice_tmul (v : Wedge n r) (x : X.Space) (q : Dual ℂ (Wedge n r)) :
    wedgeSlice X r p v (x ⊗ₜ[ℂ] q) = p x * q v := rfl

private theorem monomial_detect (w : (Y).Space) (v : Wedge n r) (h : wedgeSlice X r p v w ≠ 0) :
    ∃ f : Fin r → Fin n, wedgeSlice X r p (monomial f) w ≠ 0 := by
  by_contra! hn
  let L : Wedge n r →ₗ[ℂ] ℂ := (wedgeSlice X r p).flip w
  have he : L = 0 := by
    apply ((Pi.basisFun ℂ (Fin n)).exteriorPower r).ext
    intro s
    rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family,LinearMap.zero_apply]
    simpa only [Function.comp_def,Pi.basisFun_apply,L,LinearMap.flip_apply,monomial] using
      hn (Set.powersetCard.ofFinEmbEquiv.symm s)
  exact h (LinearMap.congr_fun he v)

private theorem slice_unit (a b : Fin n) (d : ℂ)
    (hd : ∀ x, p (realUnits X.lieAction a b x) = d * p x)
    (v : Wedge n r) (w : (Y).Space) :
    wedgeSlice X r p v (realUnits (Y).lieAction a b w) =
      (d + if a = b then c else 0) * wedgeSlice X r p v w -
        wedgeSlice X r p (wedgeAction n r a b v) w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]; ring
  | tmul x q =>
    change wedgeSlice X r p v (realUnits X.lieAction a b x ⊗ₜ[ℂ] q +
      x ⊗ₜ[ℂ] realUnits (shiftedWedgePair n r c).lieAction a b q) = _
    rw [shiftedWedgePair_unit,map_add,wedgeSlice_tmul,wedgeSlice_tmul,hd,shiftedWedge,traceShift]
    split <;> simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.zero_apply,dualAction_apply,smul_eq_mul,wedgeSlice_tmul] <;> ring

private theorem slice_diag (lam : Fin n → ℂ)
    (hd : ∀ a x, p (realUnits X.lieAction a a x) = (lam a + rho n a) * p x)
    (f : Fin r → Fin n) (a : Fin n) (w : (Y).Space) :
    wedgeSlice X r p (monomial f) (realUnits (Y).lieAction a a w) =
      (exteriorShift lam c f a + rho n a) * wedgeSlice X r p (monomial f) w := by
  by_cases hf : Function.Injective f
  · rw [slice_unit X r c p a a _ (hd a),ite_eq_left rfl,exteriorShift]
    by_cases h : ∃ i, f i = a
    · rw [ite_eq_left h]
      obtain ⟨i,rfl⟩ := h
      rw [replace_index hf,Function.update_eq_self]
      ring
    · rw [ite_eq_right h,wedgeAction_absent _ _ _ h,map_zero,LinearMap.zero_apply]
      ring
  · rw [zero_monomial hf,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,mul_zero]

private theorem slice_upper
    (hu : ∀ a b, a < b → ∀ x, p (realUnits X.lieAction a b x) = 0)
    (f : Fin r → Fin n) (a b : Fin n) (hab : a < b) (w : (Y).Space)
    (h : ∀ g, indexSum g < indexSum f → wedgeSlice X r p (monomial g) w = 0) :
    wedgeSlice X r p (monomial f) (realUnits (Y).lieAction a b w) = 0 := by
  by_cases hf : Function.Injective f
  · rw [slice_unit X r c p a b 0 (by simp [hu a b hab]),ite_eq_right hab.ne,add_zero,zero_mul]
    by_cases hb : ∃ j, f j = b
    · obtain ⟨j,rfl⟩ := hb
      rw [replace_index hf,h _ (update_lt _ _ _ hab),sub_zero]
    · rw [wedgeAction_absent _ _ _ hb,map_zero,LinearMap.zero_apply,sub_zero]
  · rw [zero_monomial hf,map_zero,LinearMap.zero_apply]

/-- A lower root killing the functional forbids selecting its row without its
column. The shift of the infinitesimal character respects all these restrictions. -/
def RealDualExteriorWeights : Prop :=
  ∀ {n : ℕ} (X : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (r : ℕ) (c : ℂ)
    (p : Dual ℂ X.Space) (lam : Fin n → ℂ) (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ),
    (∀ a x, p (realUnits X.lieAction a a x) = (lam a + rho n a) * p x) →
    (∀ a b, a < b → ∀ x, p (realUnits X.lieAction a b x) = 0) →
    (∀ z : (glReal n).envelopingCenter, χ z = 1 → ∃ w v,
      wedgeSlice X r p v (lift ℂ (wedgeTensor X r c).lieAction z.val w) ≠ 0) →
    ∃ f : Fin r → Fin n, Function.Injective f ∧ χ = dualExteriorCharacter (exteriorShift lam c f) ∧
      ∀ a b, b < a → (∀ x, p (realUnits X.lieAction a b x) = 0) → (∃ j, f j = a) → ∃ j, f j = b

#check RealDualExteriorWeights

theorem realDualExteriorWeights : RealDualExteriorWeights := by
  intro n X r c p lam χ hd hu hn
  obtain ⟨f,hχ,w,hw,hmin⟩ := realFunctionalSpectrum (wedgeTensor X r c).lieAction
    (fun f => wedgeSlice X r p (monomial f)) indexSum (exteriorShift lam c) χ
    (slice_diag X r c p lam hd) (slice_upper X r c p hu) (by
      intro z hz
      obtain ⟨x,v,hv⟩ := hn z hz
      obtain ⟨g,hg⟩ := monomial_detect X r c p _ v hv
      exact ⟨g,x,hg⟩)
  have hf : Function.Injective f := by
    by_contra h
    rw [zero_monomial h,map_zero,LinearMap.zero_apply] at hw
    exact hw rfl
  refine ⟨f,hf,hχ,?_⟩
  rintro a b hab hlow ⟨j,rfl⟩
  by_contra hb
  let g := Function.update f j b
  have hg : wedgeAction n r (f j) b (monomial g) = monomial f := by
    have he := replace_index (update_inj hf j hb) j (f j)
    rw [Function.update_self,Function.update_idem,Function.update_eq_self] at he
    exact he
  have h := (hmin g (update_lt f j b hab)).2 (f j) b
  rw [slice_unit X r c p _ _ 0 (by simp [hlow]),ite_eq_right hab.ne',add_zero,zero_mul,hg,
    zero_sub,neg_eq_zero] at h
  exact hw h

end Langlands.NormalizedIntertwining.Archimedean.HighestStep
