import Langlands.Ngo.Counting.PeriodicActionH1
import Langlands.Ngo.Counting.LocalFrobeniusProof
import Langlands.Ngo.Counting.UnramifiedComparisonProof
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Extending the orbits and evaluating locally constant cocycles -/

namespace Langlands.Ngo.Counting

open Function GroupTheory ProfiniteCohomology
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v

section

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {F : Γ} (hF : IsZHatGenerator F) {P : Type v} [CommGroup P] (s : P ≃* P)
  (hp : ∀ x, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n x)

include hF hp

omit [CompactSpace Γ] in
private theorem orbitExtension (x : P) :
    ∃ f : Γ → P, IsLocallyConstant f ∧ ∀ m : ℕ, f (F ^ m) = s^[m] x := by
  obtain ⟨n, hn, hx⟩ := hp x
  obtain ⟨d, hd, hdF⟩ := hF.exists_hom n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun g => s^[(d g).toAdd.val] x,
    (Langlands.MonoidHom.isLocallyConstant_of_isOpen_ker d hd).comp
      (fun a => s^[a.toAdd.val] x), ?_⟩
  intro m
  have he : (d (F ^ m)).toAdd = (m : ZMod n) := by
    rw [map_pow, hdF]
    change m • (1 : ZMod n) = _
    simp
  change s^[(d (F ^ m)).toAdd.val] x = _
  rw [he, ZMod.val_natCast, hx.iterate_mod_apply]

private theorem periodicExtension :
    ∃ a : MulDistribMulAction Γ P, ExtendsPeriodicAction F s a ∧
      ∀ a', ExtendsPeriodicAction F s a' → ∀ g x, a'.smul g x = a.smul g x := by
  choose c hc hpow using orbitExtension hF s hp
  have hd : DenseRange (fun n : ℕ => F ^ n) := denseRange_zpow_iff_pow.mp hF.dense
  have shift (x : P) (m : ℕ) : (fun h => c x (F ^ m * h)) = fun h => s^[m] (c x h) := by
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense
      ((hc x).comp_continuous (continuous_const.mul continuous_id)) ((hc x).comp _) hd
    rintro _ ⟨n, rfl⟩
    change c x (F ^ m * F ^ n) = s^[m] (c x (F ^ n))
    rw [← pow_add, hpow, hpow, iterate_add_apply]
  have act (g h : Γ) (x : P) : c x (g * h) = c (c x h) g := by
    suffices he : (fun y => c x (y * h)) = (fun y => c (c x h) y) from congrFun he g
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense
      ((hc x).comp_continuous (continuous_id.mul continuous_const)) (hc _) hd
    rintro _ ⟨m, rfl⟩
    exact (congrFun (shift x m) h).trans (hpow (c x h) m).symm
  let a : MulDistribMulAction Γ P := {
    smul := fun g x => c x g
    one_smul := fun x => by
      change c x 1 = x
      simpa using hpow x 0
    mul_smul := act
    smul_mul := fun g x y => by
      suffices he : c (x*y) = fun t => c x t * c y t from congrFun he g
      apply Langlands.IsLocallyConstant.eq_of_eqOn_dense (hc _) ((hc x).mul (hc y)) hd
      rintro _ ⟨m, rfl⟩
      change c (x*y) (F ^ m) = c x (F ^ m) * c y (F ^ m)
      rw [hpow, hpow, hpow]
      induction m with
      | zero => rfl
      | succ m ih => simp only [iterate_succ_apply', ih, map_mul]
    smul_one := fun g => by
      suffices he : c 1 = fun _ => 1 from congrFun he g
      apply Langlands.IsLocallyConstant.eq_of_eqOn_dense (hc _) (IsLocallyConstant.const 1) hd
      rintro _ ⟨m, rfl⟩
      change c 1 (F ^ m) = 1
      rw [hpow]
      exact (show IsFixedPt s 1 from map_one s).iterate m }
  refine ⟨a, ⟨fun x => ?_, hc⟩, ?_⟩
  · change c x F = s x
    simpa using hpow x 1
  intro a' ha' g x
  suffices he : (fun t => a'.smul t x) = c x from congrFun he g
  apply Langlands.IsLocallyConstant.eq_of_eqOn_dense (ha'.2 x) (hc x) hd
  rintro _ ⟨m, rfl⟩
  change a'.smul (F ^ m) x = c x (F ^ m)
  rw [hpow]
  induction m with
  | zero => rw [pow_zero]; exact a'.one_smul x
  | succ m ih =>
    rw [pow_succ', iterate_succ_apply']
    exact (a'.mul_smul F (F^m) x).trans ((ha'.1 _).trans (congrArg s ih))

private theorem periodicEvaluation [a : MulDistribMulAction Γ P]
    (ha : ExtendsPeriodicAction F s a) : ∃! e, EvaluatesPeriodicH1 (P := P) F s e := by
  let I : Subgroup Γ := ⊥
  have h : IsFrobeniusLift I F :=
    isFrobeniusLift_of_degree I (ContinuousMonoidHom.id Γ) IsOpenMap.id
      (by ext g; exact Iff.rfl) F hF
  have hi (i : I) : i.val = 1 := i.property
  have hm (x : P) : x ∈ fixedGroup I P := by
    intro i
    change i.val • x = x
    rw [hi, one_smul]
  have hz1 (z : Cocycle Γ P) : z.val 1 = 1 := by
    have hz := z.property 1 1
    rw [mul_one, one_smul] at hz
    exact (mul_left_cancel ((mul_one _).trans hz) : 1 = z.val 1).symm
  have hv : TrivialOnInertia I P := by
    intro z _
    exact ⟨1, fun i => by simp [hi i, hz1 z]⟩
  obtain ⟨ρ, ⟨hr, _, _⟩, _⟩ := h.invariantAction P ha.2
  obtain ⟨e, he, _⟩ := unramifiedComparison Γ I F h P ha.2 hv ρ hr P s
    (fixedGroup I P).subtype Subtype.val_injective (fun x => (hr x).trans (ha.1 _))
    (fun x _ _ _ => ⟨⟨x, hm x⟩, rfl⟩) P s (MonoidHom.id P) surjective_id (fun _ => rfl) hp
    (by
      intro n _ x hx
      have hx' : x = 1 := hx
      refine ⟨1, one_mem _, ?_⟩
      rw [hx', one_mul]
      exact (show IsFixedPt s 1 from map_one s).iterate n)
  have eval : EvaluatesPeriodicH1 F s e := by
    intro z hz
    exact he z hz 1 (fun i => by simp [hi i, hz1 z]) ⟨z.val F, hm _⟩ (by simp)
  refine ⟨e, eval, ?_⟩
  intro e' he'
  apply MulEquiv.ext
  rintro ⟨_, z, hz, rfl⟩
  exact Subtype.ext ((he' z hz).trans (eval z hz).symm)

end

/-- The unique locally constant action extending the generator and its
evaluation isomorphism on first cohomology. -/
theorem periodicActionH1 : PeriodicActionH1Statement.{u,v} := by
  intro Γ _ _ _ _ F hF P _ s hp
  exact ⟨periodicExtension hF s hp, fun ha => periodicEvaluation hF s hp ha⟩

end Langlands.Ngo.Counting
