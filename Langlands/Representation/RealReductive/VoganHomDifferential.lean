import Langlands.Representation.CompactFiniteTensorRepresentation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiation on the finite vectors of a Hom representation -/

noncomputable section

namespace Langlands.FiniteVectors

open Langlands.Representation (HasContinuousFiniteOrbits exists_orbit_expansion)

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

local notation "H" => V →ₗ[ℂ] W

/-- The derivative on Hom, with `X` the derivative on the source along the
inverse curve and `Y` the derivative on the target along the original curve. -/
def homDifferential (X : Module.End ℂ V) (Y : Module.End ℂ W) : Module.End ℂ (H) where
  toFun f := Y.comp f + f.comp X
  map_add' f g := by ext; simp; abel
  map_smul' c f := by ext; simp [smul_add]

private theorem eval_induction (S : Submodule ℂ (H)) [FiniteDimensional ℂ S]
    (P : (S →ₗ[ℂ] ℂ) → Prop)
    (he : ∀ (x : V) (l : W →ₗ[ℂ] ℂ), P (l.comp ((LinearMap.applyₗ x).comp S.subtype)))
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f + g)) (hs : ∀ c : ℂ, ∀ f, P f → P (c • f))
    (φ : S →ₗ[ℂ] ℂ) : P φ := by
  let e (i : V × (W →ₗ[ℂ] ℂ)) := i.2.comp ((LinearMap.applyₗ i.1).comp S.subtype)
  have h : φ ∈ Submodule.span ℂ (Set.range e) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hf0 : f = 0 := by
      apply Subtype.ext
      ext x
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hf) (x,l))
    rw [hf0]
    exact Submodule.zero_mem _
  induction h using Submodule.span_induction with
  | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact he _ _
  | zero => exact hz
  | add f g _ _ hf hg => exact ha f g hf hg
  | smul c f _ hf => exact hs c f hf

variable {ρ : Representation ℂ K V} {σ : Representation ℂ K W}

theorem continuous_linHom [TopologicalSpace K] [ContinuousInv K]
    (hρ : HasContinuousFiniteOrbits ρ) (hσ : HasContinuousFiniteOrbits σ)
    {f : V →ₗ[ℂ] W} (hf : IsFiniteVector (ρ.linHom σ) f) (φ : (H) →ₗ[ℂ] ℂ) :
    Continuous fun k => φ (ρ.linHom σ k f) := by
  let S := orbitSpan (ρ.linHom σ) f
  let : FiniteDimensional ℂ S := hf
  let g (k : K) : S := ⟨_, action_mem_orbitSpan (ρ.linHom σ) k f⟩
  refine eval_induction S (fun l => Continuous fun k => l (g k)) ?_ continuous_const
    (fun _ _ ha hb => ha.add hb) (fun c _ ha => continuous_const.mul ha) (φ.comp S.subtype)
  intro x l
  obtain ⟨n, e, a, he⟩ := exists_orbit_expansion x (hρ.1 x)
  change Continuous fun k => l (σ k (f (ρ k⁻¹ x)))
  have h (k : K) : l (σ k (f (ρ k⁻¹ x))) = ∑ i, a i (ρ k⁻¹ x) * l (σ k (f (e i))) := by
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => ((hρ.2 x (a i)).comp continuous_inv).mul (hσ.2 _ _)

private theorem deriv_eval {γ : ℝ → K} (h0 : γ 0 = 1)
    {X : Module.End ℂ V} {Y : Module.End ℂ W} (x : V) (hx : IsFiniteVector ρ x)
    (hd : ∀ l : V →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (ρ (γ t)⁻¹ x)) (l (X x)) 0)
    (he : ∀ y, ∀ l : W →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (σ (γ t) y)) (l (Y y)) 0)
    (f : H) (l : W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => l (σ (γ t) (f (ρ (γ t)⁻¹ x)))) (l (homDifferential X Y f x)) 0 := by
  obtain ⟨n, e, a, ha⟩ := exists_orbit_expansion x hx
  have hb (k : K) (p : W →ₗ[ℂ] ℂ) :
      p (f (ρ k x)) = ∑ i, a i (ρ k x) * p (f (e i)) := by
    conv_lhs => rw [ha k]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hX : (∑ i, a i (X x) * l (f (e i))) = l (f (X x)) := by
    have hs : HasDerivAt (fun t => ∑ i, a i (ρ (γ t)⁻¹ x) * l (f (e i)))
        (∑ i, a i (X x) * l (f (e i))) 0 :=
      HasDerivAt.fun_sum fun i _ => (hd (a i)).mul_const _
    exact (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hb (γ t)⁻¹ l)).unique
      (hd (l.comp f))
  have ht : HasDerivAt (fun t => ∑ i, a i (ρ (γ t)⁻¹ x) * l (σ (γ t) (f (e i))))
      (∑ i, (a i (X x) * l (f (e i)) + a i (ρ 1 x) * (l.comp Y) (f (e i)))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [h0, inv_one, map_one, Module.End.one_apply, LinearMap.comp_apply] using
      (hd (a i)).fun_mul (he (f (e i)) l)
  rw [Finset.sum_add_distrib, hX, ← hb 1 (l.comp Y), map_one, Module.End.one_apply, add_comm,
    LinearMap.comp_apply, ← map_add] at ht
  exact ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hb (γ t)⁻¹ (l.comp (σ (γ t))))

theorem hasDerivAt_linHom {γ : ℝ → K} (h0 : γ 0 = 1)
    {X : Module.End ℂ V} {Y : Module.End ℂ W} (hρ : ∀ x, IsFiniteVector ρ x)
    (hd : ∀ x, ∀ l : V →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (ρ (γ t)⁻¹ x)) (l (X x)) 0)
    (he : ∀ y, ∀ l : W →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (σ (γ t) y)) (l (Y y)) 0)
    {f : V →ₗ[ℂ] W} (hf : IsFiniteVector (ρ.linHom σ) f) (φ : (H) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => φ (ρ.linHom σ (γ t) f)) (φ (homDifferential X Y f)) 0 := by
  let S := orbitSpan (ρ.linHom σ) f ⊔ Submodule.span ℂ {homDifferential X Y f}
  let : FiniteDimensional ℂ (orbitSpan (ρ.linHom σ) f) := hf
  let : FiniteDimensional ℂ S := by unfold S; infer_instance
  let g (t : ℝ) : S := ⟨_, Submodule.mem_sup_left (action_mem_orbitSpan _ (γ t) f)⟩
  let u : S := ⟨homDifferential X Y f, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
  refine eval_induction S (fun l => HasDerivAt (fun t => l (g t)) (l u) 0)
    (fun x l => deriv_eval h0 x (hρ x) (hd x) he f l) (hasDerivAt_const _ _)
    (fun _ _ ha hb => ha.fun_add hb) (fun c _ ha => ha.const_mul c) (φ.comp S.subtype)

end Langlands.FiniteVectors
