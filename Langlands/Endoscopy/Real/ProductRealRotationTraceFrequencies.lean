import Langlands.Endoscopy.Real.ProductRealRotationTraceDenominator
import Langlands.Endoscopy.Real.RealEllipticFourierProof
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Distinct frequencies in the twisted elliptic numerator -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology Filter

section Separation
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PreconnectedSpace H]

theorem eq_characters_of_eventuallyEq {M : Type*} [Monoid M] {f g : H →* M} {x : H}
    (h : f =ᶠ[𝓝 x] g) : f = g := by
  let L := f.eqLocus g
  have ho := L.isOpen_of_mem_nhds (g := x) h
  have hc : IsClopen (L : Set H) := ⟨L.isClosed_of_isOpen ho,ho⟩
  apply MonoidHom.ext
  intro y
  change y ∈ (L : Set H)
  rw [hc.eq_univ ⟨1,L.one_mem⟩]
  exact Set.mem_univ _

/-- Distinct characters on a connected group are linearly independent on every
neighborhood. Translation eliminates a term while retaining a neighborhood. -/
theorem eq_zero_of_eventually_sum_characters {ι : Type*} {χ : ι → H →* ℂ}
    (hi : Function.Injective χ) (s : Finset ι) (c : ι → ℂ) {x : H}
    (h : ∀ᶠ y in 𝓝 x, ∑ i ∈ s, c i * χ i y = 0) : ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert a s ha ih =>
    have hz (i) (his : i ∈ s) : c i = 0 := by
      by_contra hn
      suffices χ i = χ a from ha (hi this ▸ his)
      apply eq_characters_of_eventuallyEq (x := 1)
      have ht : Tendsto (fun z => z * x) (𝓝 1) (𝓝 x) :=
        (continuous_id.mul_const x).tendsto' _ _ (one_mul x)
      filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with z hz
      have ht' : Tendsto (fun y => z * y) (𝓝 x) (𝓝 (z * x)) := (continuous_const.mul continuous_id).tendsto x
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (ih (fun j => c j * (χ j z - χ a z)) ?_ i his)).resolve_left hn
      filter_upwards [h,ht'.eventually hz] with y hy hzy
      have he : ∑ j ∈ insert a s, c j * (χ j z - χ a z) * χ j y = 0 := by
        calc
          _ = (∑ j ∈ insert a s, c j * χ j (z * y)) - χ a z * ∑ j ∈ insert a s, c j * χ j y := by
            rw [Finset.mul_sum,← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]
            ring
          _ = 0 := by rw [hzy,hy,mul_zero,sub_zero]
      simpa only [Finset.sum_insert ha,sub_self,mul_zero,zero_mul,zero_add] using he
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl | his
    · have he := h.self_of_nhds
      rw [Finset.sum_insert ha,Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_mul]),add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right ((Group.isUnit x).map (χ i)).ne_zero
    · exact hz i his

end Separation

variable {m : ℕ} {k : Fin m → ℕ}

/-- Exponents on the fixed circles in their original order. -/
def twistedFrequency (k : Fin m → ℕ) (w : SignedOrder m) : Fin m → ℤ := fun j =>
  let i := w.1.symm j
  if w.2 i then -(k i : ℤ) else k i

theorem twistedFrequency_apply (w : SignedOrder m) (i : Fin m) :
    twistedFrequency k w (w.1 i) = if w.2 i then -(k i : ℤ) else k i := by
  simp only [twistedFrequency,Equiv.symm_apply_apply]

theorem twistedFrequency_injective (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    Function.Injective (twistedFrequency k) := by
  intro w v he
  have hab (j) : w.1.symm j = v.1.symm j := by
    apply ha.injective
    have h := congrArg Int.natAbs (congrFun he j)
    unfold twistedFrequency at h
    dsimp only at h
    split at h <;> split at h <;> simpa using h
  have h1 : w.1 = v.1 := Equiv.symm_bijective.injective (Equiv.ext hab)
  refine Prod.ext h1 (funext fun i => ?_)
  have h := congrFun he (w.1 i)
  rw [twistedFrequency_apply,h1,twistedFrequency_apply] at h
  have := hp i
  cases hw : w.2 i <;> cases hv : v.2 i <;> simp [hw,hv] at h ⊢ <;> omega

/-- The character contributed by one signed order before its orientation factor. -/
def twistedWave (k : Fin m → ℕ) (w : SignedOrder m) : CompactElliptic m →* ℂ where
  toFun u := (ellipticCharacter (stableWeight k) (w.pullCircle u)).val
  map_one' := by
    rw [show w.pullCircle 1 = 1 by funext i; simp [SignedOrder.pullCircle],map_one,Units.val_one]
  map_mul' u v := by
    have h : w.pullCircle (u * v) = w.pullCircle u * w.pullCircle v := by
      funext i
      simp only [SignedOrder.pullCircle,Pi.mul_apply]
      split <;> simp [mul_comm]
    rw [h,map_mul,Units.val_mul]

theorem twistedWave_eq (w : SignedOrder m) (u : CompactElliptic m) :
    twistedWave k w u = (∏ i, Circle.toUnits (u (some i)) ^ twistedFrequency k w i : ℂˣ).val := by
  change (∏ i, Circle.toUnits (w.pullCircle u i) ^ stableWeight k i : ℂˣ).val = _
  rw [Fintype.prod_option,show stableWeight k none = 0 from rfl,pow_zero,one_mul,
    ← Equiv.prod_comp w.1 (fun i => Circle.toUnits (u (some i)) ^ twistedFrequency k w i)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [twistedFrequency_apply]
  change Circle.toUnits (if w.2 i then (u (some (w.1 i)))⁻¹ else u (some (w.1 i))) ^ k i = _
  split <;> simp only [map_inv,zpow_neg,zpow_natCast,inv_pow]

theorem twistedWave_injective (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    Function.Injective (twistedWave k) := by
  intro w v he
  let d (w : SignedOrder m) : Frequency m := (1,Multiplicative.ofAdd (twistedFrequency k w))
  have hd : d w = d v := by
    apply (wave_bijective m).injective
    apply ContinuousMonoidHom.ext
    rintro ⟨z,t⟩
    let u : CompactElliptic m := fun i => Option.elim i 1 t
    have h := DFunLike.congr_fun he u
    rw [twistedWave_eq,twistedWave_eq] at h
    exact congrArg (signLabel m 1 z * ·) (Units.ext h)
  exact twistedFrequency_injective ha hp (congrArg (fun a => a.2.toAdd) hd)

theorem dense_twistedNumerator_ne_iff (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (t y : PairSigns m) :
    Dense {u | twistedNumerator t k u y ≠ 0} ↔
      y none = t none ∧ positivePlanes y = positivePlanes t := by
  rw [← (realEllipticWeylSum m t).1 y]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h.nonempty
    by_contra! hn
    exact hu (by simp [twistedNumerator,hn])
  · rintro ⟨w,hw⟩
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x,hx⟩
    by_contra hn
    let c (v : SignedOrder m) := if v.pullSigns t = y then (twistedOrientation v)⁻¹ else 0
    have h : ∀ᶠ u in 𝓝 x, ∑ v, c v * twistedWave k v u = 0 := by
      filter_upwards [hU.mem_nhds hx] with u hu
      have he : twistedNumerator t k u y = 0 := Classical.byContradiction fun h => hn ⟨u,hu,h⟩
      simpa only [twistedNumerator,c,ite_mul,zero_mul,twistedWave,MonoidHom.coe_mk,OneHom.coe_mk] using he
    have he := eq_zero_of_eventually_sum_characters (twistedWave_injective ha hp) _ c h w (Finset.mem_univ _)
    simp [c,hw,twistedOrientation_ne w] at he

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
