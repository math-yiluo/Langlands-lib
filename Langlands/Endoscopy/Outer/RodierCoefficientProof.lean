import Langlands.Endoscopy.Outer.RodierCoefficientStatement

/-! # Computing the twisted regular germ on the compact approximation -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Whittaker HarmonicAnalysis Filter MeasureTheory

universe g r

namespace RodierSequence

variable {L : LocalGroup.{g}} {ε : L.X} {X : Type g} [TopologicalSpace X]
  {V : Type r} [AddCommGroup V] [Module ℂ V]
  (R : RodierSequence L ε X) (ρ : Representation ℂ L.X V) (hρ : IsAdmissible ρ)

private theorem translate_projector (n : ℕ) (k : R.K n) :
    Hecke.TestFunction.leftTranslate k.val (R.projector n) =
      (R.η n k : ℂ) • R.projector n := by
  ext x
  change R.projector n (k.val⁻¹ * x) = (R.η n k : ℂ) * R.projector n x
  by_cases hx : x ∈ R.K n
  · let y : R.K n := ⟨x, hx⟩
    change R.projector n (k⁻¹ * y).val = (R.η n k : ℂ) * R.projector n y.val
    rw [R.inside, R.inside, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv_rev, inv_inv]
    ac_rfl
  · have hkx : k.val⁻¹ * x ∉ R.K n := by
      intro h
      exact hx (by simpa using (R.K n).mul_mem k.property h)
    rw [R.outside n _ hkx, R.outside n _ hx, mul_zero]

private theorem projector_mem (n : ℕ) (v : V) :
    Hecke.integratedAction L.haar ρ hρ.1 (R.projector n) v ∈ R.space ρ n := by
  intro k
  rw [← Hecke.integratedAction_leftTranslate, R.translate_projector, map_smul]
  rfl

private theorem projector_fixes (n : ℕ) (v : V) (hv : v ∈ R.space ρ n) :
    Hecke.integratedAction L.haar ρ hρ.1 (R.projector n) v = v := by
  let m : ℂ := (L.haar (R.K n : Set L.X)).toReal
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (ENNReal.toReal_pos
    ((R.K n).isOpen.measure_pos L.haar ⟨1, (R.K n).one_mem⟩).ne' (R.compact n).measure_ne_top))
  have hp (x : L.X) : R.projector n x • ρ x v =
      (R.K n : Set L.X).indicator (fun _ => m⁻¹ • v) x := by
    by_cases hx : x ∈ R.K n
    · let k : R.K n := ⟨x, hx⟩
      rw [Set.indicator_of_mem hx]
      change R.projector n k.val • ρ k.val v = m⁻¹ • v
      rw [R.inside, hv k, smul_smul, mul_assoc, inv_mul_cancel₀ (R.η n k).ne_zero, mul_one]
    · rw [Set.indicator_of_notMem hx, R.outside n x hx, zero_smul]
  rw [Hecke.integratedAction_eq_sum_of_presentation L.haar ρ hρ.1 (R.projector n) v
    {()} (fun _ => (R.K n : Set L.X)) (fun _ => m⁻¹ • v)
    (fun _ _ => (R.K n).isOpen.measurableSet) (fun _ _ _ => (R.compact n).measure_lt_top)
    (fun x => by rw [Finset.sum_singleton]; exact hp x), Finset.sum_singleton]
  exact smul_inv_smul₀ hm v

private theorem twist_mem (hε : ε ^ 2 = 1) (n : ℕ) {v : V} (hv : v ∈ R.space ρ n) :
    ρ ε v ∈ R.space ρ n := by
  intro k
  obtain ⟨j, hj, hη⟩ := R.stable n k
  have he : ε * ε = 1 := by rwa [pow_two] at hε
  have hk : k.val * ε = ε * j.val := by
    apply mul_left_cancel (a := ε)
    rw [← mul_assoc, hj, mul_assoc, he, ← mul_assoc, he, mul_one, one_mul]
  rw [← Module.End.mul_apply, ← map_mul, hk, map_mul, Module.End.mul_apply, hv j, map_smul, hη]

private theorem distribution_twisted {U : Subgroup L.X} {χ : U →* ℂˣ} (h : Preserves ε U χ)
    (hε : ε ^ 2 = 1) (n : ℕ) (hb : Function.Bijective (R.restriction U χ ρ n)) :
    Character.distribution L.haar ρ hρ (R.twisted n) = whittakerTrace h ρ := by
  have hsub : R.space ρ n ≤ (Hecke.integratedAction L.haar ρ hρ.1 (R.projector n)).range :=
    fun v hv => ⟨v, R.projector_fixes ρ hρ n v hv⟩
  let := Hecke.integratedAction_finiteDimensional_range L.haar ρ hρ (R.projector n)
  let := Submodule.finiteDimensional_of_le hsub
  have hrange : (Hecke.integratedAction L.haar ρ hρ.1 (R.twisted n)).range ≤ R.space ρ n := by
    rintro _ ⟨v, rfl⟩
    rw [twisted, Hecke.integratedAction_leftTranslate]
    exact R.twist_mem ρ hε n (R.projector_mem ρ hρ n v)
  let T := FiniteRankEnd.onSubspace (Hecke.integratedAction L.haar ρ hρ.1 (R.twisted n))
    (R.space ρ n) hrange
  have hT (v : R.space ρ n) : (T v).val = ρ ε v.val := by
    change Hecke.integratedAction L.haar ρ hρ.1 (R.twisted n) v.val = _
    rw [twisted, Hecke.integratedAction_leftTranslate, R.projector_fixes ρ hρ n _ v.property]
  let e := LinearEquiv.ofBijective (R.restriction U χ ρ n) hb
  have he : e.conj (pullback h ρ) = Module.Dual.transpose T := by
    apply LinearMap.ext
    intro φ
    obtain ⟨ℓ, rfl⟩ := e.surjective φ
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply LinearMap.ext
    intro v
    change ℓ.val (ρ ε (ρ (R.t n) v.val)) = ℓ.val (ρ (R.t n) (T v).val)
    rw [hT, ← Module.End.mul_apply, ← map_mul, (R.commutes n).eq, map_mul, Module.End.mul_apply]
  calc
    _ = LinearMap.trace ℂ _ T :=
      Character.distribution_eq_subspace L.haar ρ hρ _ (R.space ρ n) hrange
    _ = LinearMap.trace ℂ _ (Module.Dual.transpose T) := (LinearMap.trace_transpose' T).symm
    _ = whittakerTrace h ρ := by rw [← he, LinearMap.trace_conj']; rfl

end RodierSequence

theorem rodierCoefficient : RodierCoefficientStatement.{g,r} := by
  intro L _ ε U χ h X _ _ Q D M R π c hε hcompat hstab hloc
  have htrace : ∀ᶠ n in atTop,
      L.theta π (R.twisted n) = whittakerTrace h (L.model π).representation := by
    filter_upwards [hstab] with n hn
    exact R.distribution_twisted (L.model π).representation π.property h hε n hn
  obtain ⟨hshrink, hlie, hiso, hdesc⟩ := hcompat
  obtain ⟨a, S, hS, hexp⟩ := hloc
  have hinv : (L.theta π).IsConjugationInvariant :=
    Character.distribution_isConjugationInvariant L.haar _ π.property
  have hc : c = D.jacobian * whittakerTrace h (L.model π).representation := by
    obtain ⟨n, hn, ht, ⟨hreg, hother⟩, hd⟩ :=
      ((hlie S hS).and (htrace.and (hiso.and hdesc))).exists
    have he := hexp (R.lie n) hn
    rw [← hd _ hinv, ht, hreg, mul_one] at he
    simpa [hother] using he.symm
  refine ⟨htrace, hc, fun _ => ⟨a, ?_⟩⟩
  intro f
  filter_upwards [hshrink f S hS] with n hn
  rw [← hc]
  exact hexp (D.shrink n f) hn

end Langlands.Endoscopy.Outer
