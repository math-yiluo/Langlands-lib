import Langlands.TraceFormula.RestrictedTensor.LocalTrace

/-! # Trace factorization at one compact open level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.RestrictedTensor

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem cyclic_eq_trace (τ : Module.End ℂ V →ₗ[ℂ] ℂ)
    (hc : ∀ a b, τ (a * b) = τ (b * a)) (x : Module.End ℂ V) :
    τ x = LinearMap.trace ℂ V x * (τ 1 / (Module.finrank ℂ V : ℂ)) := by
  classical
  by_cases hn : Module.finrank ℂ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.elim x 0, map_zero, map_zero, zero_mul]
  let b := Module.finBasis ℂ V
  let j : Fin (Module.finrank ℂ V) := ⟨0, Nat.pos_of_ne_zero hn⟩
  let e := (b.coord j).smulRight (b j)
  have he : b.coord j (b j) = 1 := by simp
  have hr (φ : Module.Dual ℂ V) (w : V) : τ (φ.smulRight w) = φ w * τ e := by
    let a := (b.coord j).smulRight w
    let c := φ.smulRight (b j)
    have h1 : a * c = φ.smulRight w := by
      ext v
      simp only [a, c, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul,
        he, one_smul]
    have h2 : c * a = φ w • e := by
      ext v
      simp [a, c, e, LinearMap.smulRight_apply, smul_smul, mul_comm]
    rw [← h1, hc, h2, map_smul, smul_eq_mul]
  have hall (y : Module.End ℂ V) : τ y = LinearMap.trace ℂ V y * τ e := by
    have hy : y = ∑ i, ((b.coord i).comp y).smulRight (b i) := by
      ext v
      rw [LinearMap.sum_apply]
      simpa only [LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
        using (b.sum_repr (y v)).symm
    rw [hy, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hr, LinearMap.trace_smulRight]
  have hne : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hall x, hall 1, LinearMap.trace_one, mul_div_cancel_left₀ _ hne]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- The trace of the level operator per dimension of the local fixed space.
The weight is zero for a zero-dimensional fixed space. -/
def kpLevelWeight (V : Type*) [AddCommGroup V] [Module ℂ V] (T : E →L[ℂ] E) : ℂ :=
  operatorTrace T / (Module.finrank ℂ V : ℂ)

/-- A possibly nonunital action of the corner on the Hilbert space, factoring through
its action on the local fixed space. -/
structure IsKPLevelAction (P : A →ₐ[ℂ] Module.End ℂ V) (L : A → E →L[ℂ] E) : Prop where
  add : ∀ a b, L (a + b) = L a + L b
  smul : ∀ (c : ℂ) a, L (c • a) = c • L a
  mul : ∀ a b, L (a * b) = L a ∘L L b
  ker : ∀ a, P a = 0 → L a = 0

/-- A commuting trace-class operator supported on the level gives a scalar multiple
of the character of the local fixed space. -/
theorem IsKPLevelAction.trace {P : A →ₐ[ℂ] Module.End ℂ V} {L : A → E →L[ℂ] E}
    (h : IsKPLevelAction P L) (hp : Function.Surjective P)
    (T : E →L[ℂ] E) (ht : IsTraceClass T) (hu : L 1 ∘L T = T)
    (hc : ∀ a, T ∘L L a = L a ∘L T) (a : A) :
    operatorTrace (L a ∘L T) = LinearMap.trace ℂ V (P a) * kpLevelWeight V T := by
  have htc (b : A) := (operatorTrace_comp_comm (L b) T ht).1
  let φ : A →ₗ[ℂ] ℂ :=
    { toFun := fun b => operatorTrace (L b ∘L T)
      map_add' := fun b c => by
        rw [h.add, ContinuousLinearMap.add_comp, operatorTrace_add _ _ (htc b) (htc c)]
      map_smul' := fun c b => by
        simp only [RingHom.id_apply, h.smul, ContinuousLinearMap.smul_comp,
          operatorTrace_smul _ _ (htc b), smul_eq_mul] }
  have hk : LinearMap.ker P.toLinearMap ≤ LinearMap.ker φ := by
    intro b hb
    change operatorTrace (L b ∘L T) = 0
    rw [h.ker b hb, ContinuousLinearMap.zero_comp, operatorTrace_zero]
  let τ := P.toLinearMap.liftOfSurjective hp ⟨φ, hk⟩
  have he (b : A) : τ (P b) = operatorTrace (L b ∘L T) :=
    LinearMap.equivOfSurjective_apply (f := P.toLinearMap) hp hk
  have hcyc (b c : Module.End ℂ V) : τ (b * c) = τ (c * b) := by
    obtain ⟨x, rfl⟩ := hp b
    obtain ⟨y, rfl⟩ := hp c
    rw [← map_mul, ← map_mul, he, he, h.mul, h.mul, ContinuousLinearMap.comp_assoc,
      (operatorTrace_comp_comm _ _ (htc y)).2.2, ContinuousLinearMap.comp_assoc,
      hc, ContinuousLinearMap.comp_assoc]
  have h1 : τ 1 = operatorTrace T := by rw [← map_one P, he, hu]
  rw [← he, cyclic_eq_trace τ hcyc, h1, kpLevelWeight]

end Langlands.KazhdanPatterson
