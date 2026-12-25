import Langlands.Stabilization.Descent.CentreParameters
import Langlands.Algebra.CoinvariantsNormTorsion
import Langlands.Topology.ComplexCharacterExtension

/-! # Restriction of parameters from the Levi centre -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.LocalDuality Multiplicative Representation

namespace CentreParameters

variable {Γ X M I : Type*} [Group Γ] [Finite Γ] [AddCommGroup X] [AddCommGroup M]
  (ρ : Representation ℤ Γ X) (σ : Representation ℤ Γ M)
  (b : Module.Basis I ℤ X) (i : X →ₗ[ℤ] M)
  (hi : Function.Injective i) (he : ∀ g x, i (ρ g x) = σ g (i x))
  (hb : ∀ g j, ∃ k, ρ g (b j) = b k)
  (H : Subgroup Γ) (a : Γ)

include hi he hb in
/-- A complex character of `X` invariant under a subgroup `K` is the composite with `i`
of a `K`-invariant character of `M`: descend to `X_K`, extend along the injective map
`X_K → M_K` and pull back. -/
private theorem extend (K : Subgroup Γ) (s : Multiplicative X →* ℂˣ)
    (hs : ∀ g ∈ K, ∀ x, s (ofAdd (ρ g x)) = s (ofAdd x)) :
    ∃ t : Multiplicative M →* ℂˣ, (∀ g ∈ K, ∀ m, t (ofAdd (σ g m)) = t (ofAdd m)) ∧
      ∀ x, t (ofAdd (i x)) = s (ofAdd x) := by
  let α := ρ.comp K.subtype
  let β := σ.comp K.subtype
  let f : IntertwiningMap α β := ⟨i, fun g => LinearMap.ext (he g.val)⟩
  let j := Coinvariants.map α β f
  have hj : Function.Injective j :=
    CoinvariantsNorm.injective_of_finite_range α β i hi (fun g => he g.val)
      (Set.finite_range β)
      (fun _ _ hn hx => CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted α b
        (fun g => hb g.val) hn hx) j (Coinvariants.map_mk f)
  let s' : fixedDual α := ⟨s, fun g => hs g.val g.property⟩
  obtain ⟨r, hr⟩ := Topology.exists_complex_character_extension
    j.toAddMonoidHom.toMultiplicative (fun _ _ h => ofAdd.injective (hj (ofAdd.injective h)))
    (onCoinvariants α s')
  refine ⟨r.comp (Coinvariants.mk β).toAddMonoidHom.toMultiplicative, ?_,
    fun x => DFunLike.congr_fun hr (ofAdd (Coinvariants.mk α x))⟩
  intro g hg m
  exact congrArg (fun y => r (ofAdd y)) (Coinvariants.mk_self_apply β ⟨g, hg⟩ m)

include hb in
/-- `1 - θ` has the same kernel as its square on the coinvariants, because a power of
the twist is trivial and the coinvariants are torsion-free. -/
private theorem semisimple (θ : Coinvariants (ρ.comp H.subtype) ≃ₗ[ℤ] Coinvariants (ρ.comp H.subtype))
    (hθ : ∀ x, θ (Coinvariants.mk (ρ.comp H.subtype) x) =
      Coinvariants.mk (ρ.comp H.subtype) (ρ a x)) :
    let d := 1 - θ.toLinearMap
    ∀ y, d (d y) = 0 → d y = 0 := by
  intro d y hy
  let τ := ρ.comp H.subtype
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective τ y
  let z := Coinvariants.mk τ x
  have hfix : θ (d z) = d z := (sub_eq_zero.mp hy).symm
  have hpow (n : ℕ) : Coinvariants.mk τ (ρ (a ^ n) x) = z - n • d z := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ← hθ, ih, map_sub, map_nsmul, hfix,
        succ_nsmul]
      have heq : θ z = z - d z := (sub_sub_cancel z (θ z)).symm
      rw [heq]
      abel
  have hz := hpow (orderOf a)
  rw [pow_orderOf_eq_one, map_one] at hz
  have hn : orderOf a • d z = 0 := by
    change z = z - orderOf a • d z at hz
    exact sub_eq_self.mp hz.symm
  exact CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted τ b
    (fun g => hb g.val) (orderOf_pos a).ne' hn

omit [Finite Γ] in
/-- A character invariant under `H` and under `a` is invariant under the subgroup they
generate. -/
private theorem joint_invariant (s : Multiplicative X →* ℂˣ)
    (hH : ∀ g ∈ H, ∀ x, s (ofAdd (ρ g x)) = s (ofAdd x))
    (ha : ∀ x, s (ofAdd (ρ a x)) = s (ofAdd x)) :
    ∀ g ∈ Subgroup.closure (insert a (H : Set Γ)), ∀ x, s (ofAdd (ρ g x)) = s (ofAdd x) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | hg
    · exact ha
    · exact hH g hg
  | one => rw [map_one]; exact fun _ => rfl
  | mul g k _ _ hg hk =>
    intro x
    rw [map_mul, Module.End.mul_apply, hg, hk]
  | inv g _ hg =>
    intro x
    exact (hg (ρ g⁻¹ x)).symm.trans (by rw [ρ.self_inv_apply])

omit [Finite Γ] in
/-- For normal `H`, composing an `H`-fixed character with `σ a` gives an `H`-fixed
character. -/
private theorem comp_fixed [hn : H.Normal] (v : fixedDual (σ.comp H.subtype)) :
    v.val.comp (σ a).toAddMonoidHom.toMultiplicative ∈ fixedDual (σ.comp H.subtype) := by
  intro g x
  let k : H := ⟨a * g.val * a⁻¹, hn.conj_mem _ g.property _⟩
  have h : σ k.val (σ a x) = σ a (σ g.val x) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    simp [k, mul_assoc]
  change v.val (ofAdd (σ a (σ g.val x))) = v.val (ofAdd (σ a x))
  rw [← h]
  exact v.property k (σ a x)

end CentreParameters

open CentreParameters in
/-- The two reductions of central parameters in MW I.3.3 (2), by restriction
to the permutation lattice of relative characters. -/
theorem centreParameters : CentreParametersStatement := by
  intro Γ X M I _ _ _ _ _ ρ σ b i hi he hb H _ a τ T θ hθ d
  have := Module.Finite.of_basis b
  have hf : Module.Finite ℤ (Coinvariants τ) :=
    Module.Finite.of_surjective (Coinvariants.mk τ) (Coinvariants.mk_surjective τ)
  have htf : Module.IsTorsionFree ℤ (Coinvariants τ) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    exact Or.inr (CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted τ b
      (fun g => hb g.val) (Int.natAbs_ne_zero.mpr hn) (natAbs_nsmul_eq_zero.mpr hx))
  refine ⟨Module.free_iff_isTorsionFree.mpr htf, hf, semisimple ρ b hb H a θ hθ, ?_⟩
  have extY {s s' : Multiplicative (Coinvariants τ) →* ℂˣ}
      (h : ∀ x, s (ofAdd (Coinvariants.mk τ x)) = s' (ofAdd (Coinvariants.mk τ x))) :
      s = s' := by
    apply MonoidHom.ext
    intro y
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective τ y.toAdd
    rw [← ofAdd_toAdd y, ← hx, h]
  let restrict (t : T) : fixedDual τ :=
    ⟨t.val.comp i.toAddMonoidHom.toMultiplicative, fun g x => by
      change t.val (ofAdd (i (ρ g.val x))) = t.val (ofAdd (i x))
      rw [he]
      exact t.property g (i x)⟩
  let r : T →* (Multiplicative (Coinvariants τ) →* ℂˣ) :=
    { toFun := fun t => onCoinvariants τ (restrict t)
      map_one' := extY fun _ => rfl
      map_mul' := fun _ _ => extY fun _ => rfl }
  have hr (t : T) (x : X) : r t (ofAdd (Coinvariants.mk τ x)) = t.val (ofAdd (i x)) := rfl
  let pull (s : Multiplicative (Coinvariants τ) →* ℂˣ) :=
    s.comp (Coinvariants.mk τ).toAddMonoidHom.toMultiplicative
  have hp (s : Multiplicative (Coinvariants τ) →* ℂˣ) (g : Γ) (hg : g ∈ H) (x : X) :
      pull s (ofAdd (ρ g x)) = pull s (ofAdd x) :=
    congrArg (fun y => s (ofAdd y)) (Coinvariants.mk_self_apply τ ⟨g, hg⟩ x)
  have hs : Function.Surjective r := by
    intro s
    obtain ⟨t, ht, hr'⟩ := CentreParameters.extend ρ σ b i hi he hb H (pull s) (hp s)
    exact ⟨⟨t, fun g => ht g.val g.property⟩, extY hr'⟩
  refine ⟨r, hr, hs, ?_, ?_, ?_⟩
  · intro t ht y
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective τ y
    rw [hθ, hr, hr, he, ht]
  · intro s
    have ha (x : X) : pull s.val (ofAdd (ρ a x)) = pull s.val (ofAdd x) := by
      change s.val (ofAdd (Coinvariants.mk τ (ρ a x))) = _
      rw [← hθ]
      exact s.property _
    obtain ⟨t, ht, hr'⟩ := CentreParameters.extend ρ σ b i hi he hb _ (pull s.val)
      (joint_invariant ρ H a _ (hp s.val) ha)
    exact ⟨⟨t, fun g => ht g.val (Subgroup.subset_closure (Set.mem_insert_of_mem _ g.property))⟩,
      ht a (Subgroup.subset_closure (Set.mem_insert _ _)), extY hr'⟩
  · intro t u
    have eval (v : T) (x : X) :
        torusDifference θ (r v) (ofAdd (Coinvariants.mk τ x)) =
          v.val (ofAdd (i x)) / v.val (ofAdd (σ a (i x))) := by
      change r v (ofAdd (Coinvariants.mk τ x - θ (Coinvariants.mk τ x))) = _
      rw [hθ, ofAdd_sub, map_div, hr, hr, he]
    refine QuotientGroup.eq_iff_div_mem.trans ?_
    constructor
    · rintro ⟨s, hs'⟩
      obtain ⟨v, rfl⟩ := hs s
      let va : T := ⟨v.val.comp (σ a).toAddMonoidHom.toMultiplicative, comp_fixed σ H a v⟩
      let w : T := t / u / (v / va)
      refine ⟨v, w, ?_, ?_⟩
      · intro x
        have h := DFunLike.congr_fun hs' (ofAdd (Coinvariants.mk τ x))
        rw [eval] at h
        exact div_eq_one.mpr h.symm
      · intro m
        exact (div_mul_cancel (t.val (ofAdd m) / u.val (ofAdd m))
          (v.val (ofAdd m) / v.val (ofAdd (σ a m)))).symm
    · rintro ⟨v, w, hw, h⟩
      refine ⟨r v, extY fun x => ?_⟩
      rw [eval]
      have h' := h (i x)
      rw [hw, one_mul] at h'
      exact h'.symm

end Langlands.Stabilization.Descent
