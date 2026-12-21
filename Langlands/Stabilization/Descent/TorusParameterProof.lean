import Langlands.Stabilization.Descent.TorusParameter
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.RingTheory.Flat.Domain
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # The degree of the map from fixed torus parameters -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Multiplicative

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

private theorem extendChar (a : Y →ₗ[ℤ] X) (ha : Function.Injective a)
    (r : Multiplicative Y →* ℂˣ) :
    ∃ s : Multiplicative X →* ℂˣ, ∀ y, s (ofAdd (a y)) = r (ofAdd y) := by
  obtain ⟨s, hs⟩ := Topology.exists_complex_character_extension
    a.toAddMonoidHom.toMultiplicative (fun _ _ h => ofAdd.injective (ha (ofAdd.injective h))) r
  exact ⟨s, fun y => DFunLike.congr_fun hs (ofAdd y)⟩

variable (θ : X ≃ₗ[ℤ] X)

private theorem fixed_iff (t : Multiplicative X →* ℂˣ) :
    t ∈ torusFixed θ ↔ ∀ x, t (ofAdd ((1 - θ.toLinearMap) x)) = 1 := by
  change (∀ x, t (ofAdd (θ x)) = t (ofAdd x)) ↔ ∀ x, t (ofAdd (x - θ x)) = 1
  simp only [ofAdd_sub, map_div, div_eq_one]
  exact forall_congr' fun _ => eq_comm

private theorem param_surj (q : X →ₗ[ℤ] Y) (a : Y →ₗ[ℤ] X)
    (hd : 1 - θ.toLinearMap = a.comp q) (ha : Function.Injective a)
    (hi : Function.Injective (q.comp a)) : Function.Surjective (torusParameter θ) := by
  intro c
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (torusDifference θ).range c
  obtain ⟨r, hr⟩ := extendChar (q.comp a) hi (t.comp a.toAddMonoidHom.toMultiplicative)
  obtain ⟨s, hs⟩ := extendChar a ha r
  have hf : t / torusDifference θ s ∈ torusFixed θ := by
    apply (fixed_iff θ _).mpr
    intro x
    change t (ofAdd ((1 - θ.toLinearMap) x)) /
      s (ofAdd ((1 - θ.toLinearMap) ((1 - θ.toLinearMap) x))) = 1
    rw [hd, div_eq_one]
    exact ((hs (q (a (q x)))).trans (hr (q x))).symm
  refine ⟨⟨_, hf⟩, ?_⟩
  change QuotientGroup.mk' (torusDifference θ).range (t / torusDifference θ s) = _
  refine (map_div (QuotientGroup.mk' (torusDifference θ).range) t (torusDifference θ s)).trans ?_
  rw [show QuotientGroup.mk' (torusDifference θ).range (torusDifference θ s) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩, div_one]

private theorem param_ker_card (q : X →ₗ[ℤ] Y) (a : Y →ₗ[ℤ] X)
    (hd : 1 - θ.toLinearMap = a.comp q) (ha : Function.Injective a)
    (hq : Function.Surjective q) :
    Nat.card (torusParameter θ).ker =
      Nat.card (Multiplicative (Y ⧸ (q.comp a).range) →* ℂˣ) := by
  let S := (q.comp a).range
  let b := S.mkQ.comp q
  let pull := fun t : Multiplicative (Y ⧸ S) →* ℂˣ => t.comp b.toAddMonoidHom.toMultiplicative
  have hf (t : Multiplicative (Y ⧸ S) →* ℂˣ) : pull t ∈ torusFixed θ := by
    apply (fixed_iff θ _).mpr
    intro x
    have h : b ((1 - θ.toLinearMap) x) = 0 := by
      rw [hd]
      exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨q x, rfl⟩
    change t (ofAdd (b ((1 - θ.toLinearMap) x))) = 1
    rw [h, ofAdd_zero, map_one]
  have hk (t : Multiplicative (Y ⧸ S) →* ℂˣ) :
      (⟨pull t, hf t⟩ : torusFixed θ) ∈ (torusParameter θ).ker := by
    obtain ⟨s, hs⟩ := extendChar a ha (t.comp S.mkQ.toAddMonoidHom.toMultiplicative)
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨s, MonoidHom.ext fun x => ?_⟩
    change s (ofAdd ((1 - θ.toLinearMap) x.toAdd)) = _
    rw [hd]
    exact hs (q x.toAdd)
  let f : (Multiplicative (Y ⧸ S) →* ℂˣ) → (torusParameter θ).ker :=
    fun t => ⟨⟨pull t, hf t⟩, hk t⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro t r h
    apply MonoidHom.ext
    intro y
    obtain ⟨x, hx⟩ := S.mkQ_surjective.comp hq y.toAdd
    rw [← ofAdd_toAdd y, ← hx]
    exact DFunLike.congr_fun (congrArg (fun z : (torusParameter θ).ker => z.val.val) h) (ofAdd x)
  · rintro ⟨⟨t, ht⟩, ht'⟩
    have hm : t ∈ (torusDifference θ).range := (QuotientGroup.eq_one_iff _).mp ht'
    obtain ⟨s, rfl⟩ := hm
    let r := s.comp a.toAddMonoidHom.toMultiplicative
    have hS : S ≤ LinearMap.ker r.toAdditiveRight.toIntLinearMap := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hq y
      have h := (fixed_iff θ _).mp ht x
      change s (ofAdd ((1 - θ.toLinearMap) ((1 - θ.toLinearMap) x))) = 1 at h
      rw [hd] at h
      exact congrArg Additive.ofMul h
    refine ⟨(S.liftQ _ hS).toAddMonoidHom.toMultiplicativeLeft, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change s (ofAdd (a (q x.toAdd))) = s (ofAdd ((1 - θ.toLinearMap) x.toAdd))
    rw [hd, LinearMap.comp_apply]

private theorem det_on_image {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (q : V →ₗ[ℚ] W) (a : W →ₗ[ℚ] V)
    (hq : Function.Surjective q) (ha : Function.Injective a)
    (d : V →ₗ[ℚ] V) (hd : d = a.comp q) (h : d.ker ≤ d.ker.comap d) :
    LinearMap.det (d.ker.mapQ d.ker d h) = LinearMap.det (q.comp a) := by
  have hk : d.ker = q.ker := by
    ext x
    rw [LinearMap.mem_ker, hd, LinearMap.comp_apply, LinearMap.mem_ker, ← map_zero a,
      ha.eq_iff]
  let e := LinearEquiv.ofBijective (d.ker.liftQ q hk.le)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ q hk),
      LinearMap.range_eq_top.mp (by rw [Submodule.range_liftQ, LinearMap.range_eq_top.mpr hq])⟩
  let v := d.ker.mapQ d.ker d h
  have he : e.toLinearMap.comp (v.comp e.symm.toLinearMap) = q.comp a := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective z
    change e (v (e.symm (e _))) = _
    rw [LinearEquiv.symm_apply_apply]
    change q (d x) = q (a (q x))
    rw [hd, LinearMap.comp_apply]
  exact (LinearMap.det_conj v e).symm.trans (congrArg LinearMap.det he)

private theorem param_det [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (q : X →ₗ[ℤ] Y) (a : Y →ₗ[ℤ] X)
    (hd : 1 - θ.toLinearMap = a.comp q) (ha : Function.Injective a)
    (hq : Function.Surjective q) :
    quotientDet ℚ θ = ((LinearMap.det (q.comp a)).natAbs : ℚ) := by
  have hd' : (1 - θ.toLinearMap).baseChange ℚ = (a.baseChange ℚ).comp (q.baseChange ℚ) := by
    rw [hd, LinearMap.baseChange_comp]
  have ha' : Function.Injective (a.baseChange ℚ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) a ha
  unfold quotientDet
  dsimp only
  rw [det_on_image _ _ (LinearMap.baseChange_surjective ℚ hq) ha' _ hd',
    ← LinearMap.baseChange_comp, LinearMap.det_baseChange]
  simp

private theorem sum_over_fibres {G H : Type*} [CommGroup G] [CommGroup H]
    (p : G →* H) (hp : Function.Surjective p) [Finite p.ker] (S : Set H) (hS : S.Finite) :
    (p ⁻¹' S).Finite ∧ ∀ f : S → ℂ,
      ∑ᶠ x : ↥(p ⁻¹' S), f ⟨p x.val, x.property⟩ =
        (Nat.card p.ker : ℂ) * ∑ᶠ y : S, f y := by
  classical
  choose s hs using hp
  have hb (y : S) (k : p.ker) : p (s y.val * k.val) = y.val := by
    rw [map_mul, hs, show p k.val = 1 from k.property, mul_one]
  let w : S × p.ker → ↥(p ⁻¹' S) :=
    fun z => ⟨s z.1.val * z.2.val, show p _ ∈ S by rw [hb]; exact z.1.property⟩
  have hw : Function.Bijective w := by
    constructor
    · rintro ⟨y,k⟩ ⟨z,l⟩ h
      have h' : s y.val * k.val = s z.val * l.val := congrArg Subtype.val h
      have hyz : y = z := Subtype.ext ((hb y k).symm.trans ((congrArg p h').trans (hb z l)))
      subst z
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
    · rintro ⟨g, hg⟩
      have hk : (s (p g))⁻¹ * g ∈ p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
      exact ⟨(⟨p g, hg⟩, ⟨_, hk⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩
  let e := Equiv.ofBijective w hw
  let := hS.fintype
  let := Fintype.ofFinite p.ker
  let := Fintype.ofEquiv _ e
  refine ⟨Set.toFinite _, fun f => ?_⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e,
    Fintype.sum_prod_type]
  have he (y : S) (k : p.ker) :
      (⟨p (e (y,k)).val, (e (y,k)).property⟩ : S) = y := Subtype.ext (hb y k)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.card_eq_fintype_card]

/-- The kernel is dual to the cokernel of the restriction of `1 - θ` to its
image lattice. Its order is the multiplicity of the parameter change. -/
theorem torusParameter_count : TorusParameterStatement := by
  intro X _ _ _ θ d hd p
  let Y := d.range
  let q : X →ₗ[ℤ] Y := d.rangeRestrict
  let a := Y.subtype
  let u := q.comp a
  have ha : Function.Injective a := Y.injective_subtype
  have hq : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have he : 1 - θ.toLinearMap = a.comp q := rfl
  have hi : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    exact ha ((hd x ((congrArg a hy).trans (map_zero a))).trans (map_zero a).symm)
  have hn : LinearMap.det u ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.mpr hi]
    exact not_not.mpr rfl
  have hc : (LinearMap.det u).natAbs = Nat.card (Y ⧸ u.range) :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective u hi).toAddEquiv
  have : Finite (Y ⧸ u.range) := Nat.finite_of_card_ne_zero (hc ▸ Int.natAbs_ne_zero.mpr hn)
  have hk : Nat.card p.ker = (LinearMap.det u).natAbs :=
    (param_ker_card θ q a he ha hq).trans
      ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (Y ⧸ u.range)) ℂ).trans
        hc.symm)
  have hf : Finite p.ker := Nat.finite_of_card_ne_zero (hk.symm ▸ Int.natAbs_ne_zero.mpr hn)
  have hp : Function.Surjective p := param_surj θ q a he ha hi
  have hdet : (Nat.card p.ker : ℚ) = quotientDet ℚ θ := by
    rw [param_det θ q a he ha hq, hk]
  refine ⟨hp, hf, hdet, fun S hS => ?_⟩
  rw [← hdet, Rat.cast_natCast]
  exact sum_over_fibres p hp S hS

end Langlands.Stabilization.Descent
