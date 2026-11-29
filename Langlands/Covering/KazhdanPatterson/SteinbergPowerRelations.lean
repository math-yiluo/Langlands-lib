import Langlands.Covering.KazhdanPatterson.CorootConcatenation
import Langlands.Covering.KazhdanPatterson.TypeASteinberg

/-! # The Steinberg relations for canonical power lifts -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (transvection toGL)
open scoped commutatorElement

universe u v

variable {r : ℕ} {F : Type u} [Field F] {W : Type v} [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F} (e : ℕ) (hq : Function.Surjective q)
  (he : (e : F) ≠ 0) (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hc hk in
private theorem commute_transvectionPowerLift_of_base (g : W) {i j : Fin (r + 1)} (hij : i ≠ j)
    (h : ∀ t : F, Commute (q g) (transvection hij t)) (t : F) :
    Commute g (transvectionPowerLift e hq hij t) := by
  have hproj (u : F) : q g * transvection hij u * (q g)⁻¹ = transvection hij (1 * u) := by
    rw [(h u).eq, mul_inv_cancel_right, one_mul]
  have hconj := conj_transvectionPowerLift e hq hc hk g hij hij 1 hproj t
  rw [one_mul] at hconj
  exact (eq_mul_of_mul_inv_eq hconj : g * transvectionPowerLift e hq hij t = _)

include he hc hk in
private theorem transvectionPowerLift_disjoint (i j k l : Fin (r + 1))
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) (t u : F) :
    ⁅transvectionPowerLift e hq hij t, transvectionPowerLift e hq hkl u⁆ = 1 := by
  apply commutatorElement_eq_one_iff_commute.mpr
  apply commute_transvectionPowerLift_of_base e hq hc hk _ hkl
  intro v
  rw [transvectionPowerLift_projects e hq he]
  exact commutatorElement_eq_one_iff_commute.mp
    (transvection_commutator_disjoint i j k l hij hkl hjk hli t v)

include he hc hk in
private theorem transvectionPowerLift_mul_degree {i j : Fin (r + 1)} (hij : i ≠ j) (t : F) :
    (transvectionPowerLift e hq hij t) ^ e = transvectionPowerLift e hq hij ((e : F) * t) := by
  let u := transvectionPowerHom e hq hc hk he hij
  change (u (Multiplicative.ofAdd t)) ^ e = u (Multiplicative.ofAdd ((e : F) * t))
  rw [← map_pow]
  change u (Multiplicative.ofAdd (e • t)) = _
  rw [nsmul_eq_mul]

include he hc hk in
private theorem transvectionPowerLift_consecutive (i j k : Fin (r + 1))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t u : F) :
    ⁅transvectionPowerLift e hq hij t, transvectionPowerLift e hq hjk u⁆ =
      transvectionPowerLift e hq hik (t * u) := by
  let s := (e : F)⁻¹ * t
  let x := transvectionPowerLift e hq hij s
  let y := transvectionPowerLift e hq hjk u
  let z := transvectionPowerLift e hq hik (s * u)
  have hp : q ⁅x, y⁆ = q z := by
    simp only [x, y, z, map_commutatorElement, transvectionPowerLift_projects e hq he]
    exact transvection_commutator_consecutive i j k hij hjk hik s u
  have hcomm : Commute ⁅x, y⁆ x := by
    apply commute_transvectionPowerLift_of_base e hq hc hk _ hij
    intro v
    rw [hp]
    change Commute (q (transvectionPowerLift e hq hik (s * u))) (transvection hij v)
    rw [transvectionPowerLift_projects e hq he]
    exact commutatorElement_eq_one_iff_commute.mp
      (transvection_commutator_disjoint i k i j hik hij hik.symm hij.symm (s * u) v)
  have hs : (e : F) * s = t := by
    dsimp only [s]
    rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
  have hx : x ^ e = transvectionPowerLift e hq hij t := by
    dsimp only [x]
    rw [transvectionPowerLift_mul_degree e hq he hc hk, hs]
  have hz : z ^ e = transvectionPowerLift e hq hik (t * u) := by
    dsimp only [z]
    rw [transvectionPowerLift_mul_degree e hq he hc hk, ← mul_assoc, hs]
  change ⁅transvectionPowerLift e hq hij t, y⁆ = _
  rw [← hx, ← hz, ← hcomm.symm.commutatorElement_pow_left]
  exact pow_eq_of_map_eq_of_central_kernel e q hc hk hp

/-- The root family in a finite-exponent special-linear extension, written in type A indices. -/
noncomputable def typeARootPowerLift (α : TypeARoot (r + 1)) (t : F) : W :=
  transvectionPowerLift e hq α.property t

include he hc hk in
private theorem typeARootPowerLift_commutator (α β : TypeARoot (r + 1))
    (h : β ≠ (typeASteinbergData r).opposite α) (t u : F) :
    ⁅typeARootPowerLift e hq α t, typeARootPowerLift e hq β u⁆ =
      (typeASteinbergData r).commutatorProduct (typeARootPowerLift e hq) α β h t u := by
  obtain ⟨⟨i, j⟩, hij⟩ := α
  obtain ⟨⟨k, l⟩, hkl⟩ := β
  change i ≠ j at hij
  change k ≠ l at hkl
  change (⟨(k, l), hkl⟩ : TypeARoot (r + 1)) ≠ TypeARoot.opposite ⟨(i, j), hij⟩ at h
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  change ⁅transvectionPowerLift e hq hij t, transvectionPowerLift e hq hkl u⁆ = _
  by_cases hm : j = k
  · subst k
    rw [dite_eq_left rfl]
    have hil : i ≠ l := by
      intro hil
      exact h (Subtype.ext (Prod.ext rfl hil.symm))
    simpa [typeARootPowerLift, SteinbergCommTerm.parameter] using
      transvectionPowerLift_consecutive e hq he hc hk i j l hij hkl hil t u
  · rw [dite_eq_right hm]
    by_cases hn : l = i
    · subst l
      rw [dite_eq_left rfl]
      have hneg {a b : Fin (r + 1)} (hab : a ≠ b) (v : F) :
          (transvectionPowerLift e hq hab v)⁻¹ = transvectionPowerLift e hq hab (-v) :=
        ((transvectionPowerHom e hq hc hk he hab).map_inv (Multiplicative.ofAdd v)).symm
      rw [← commutatorElement_inv,
        transvectionPowerLift_consecutive e hq he hc hk k i j hkl hij (Ne.symm hm), hneg]
      simp [typeARootPowerLift, SteinbergCommTerm.parameter, mul_comm]
    · rw [dite_eq_right hn]
      exact transvectionPowerLift_disjoint e hq he hc hk i j k l hij hkl hm hn t u

include he hc hk in
private theorem typeARootPowerLift_rankOne (α : TypeARoot (r + 1)) (a : Fˣ) (t : F) :
    (typeASteinbergData r).weylWord (typeARootPowerLift e hq) α a * typeARootPowerLift e hq α t *
      (typeASteinbergData r).weylWord (typeARootPowerLift e hq) α (-a) =
        typeARootPowerLift e hq ((typeASteinbergData r).opposite α) (-((a : F) ^ (-2 : ℤ)) * t) := by
  let w := rootWeylPowerLift e hq α.val.1 α.val.2 α.property
  have hw (a : Fˣ) : (typeASteinbergData r).weylWord (typeARootPowerLift e hq) α a = w a := by
    simp only [w, SteinbergPresentationData.weylWord, typeARootPowerLift, rootWeylPowerLift,
      mul_assoc, Units.val_inv_eq_inv_val]
    rfl
  rw [hw, hw]
  change w a * transvectionPowerLift e hq α.property t *
    rootWeylPowerLift e hq α.val.1 α.val.2 α.property (-a) = _
  rw [rootWeylPowerLift_neg e hq he hc hk]
  let p := Equiv.swap α.val.1 α.val.2
  let d (j : Fin (r + 1)) : Fˣ := if j = α.val.1 then -a⁻¹ else if j = α.val.2 then a else 1
  have hd : toGL (q (w a)) = GeneralLinear.monomialRepresentative p d := by
    dsimp only [w]
    rw [rootWeylPowerLift_projects e hq he]
    exact toGL_rootWeylMatrix _ _ _ _
  have hd' : (↑(d α.val.1 / d α.val.2) : F) = -((a : F) ^ (-2 : ℤ)) := by
    simp [d, α.property.symm, zpow_neg, pow_two, div_eq_mul_inv]
  have hconj := conj_transvectionPowerLift e hq hc hk (w a) α.property (p.injective.ne α.property)
    (↑(d α.val.1 / d α.val.2) : F) (monomial_conj_transvection (q (w a)) p d hd α.property) t
  have h₁ : p α.val.1 = α.val.2 := Equiv.swap_apply_left _ _
  have h₂ : p α.val.2 = α.val.1 := Equiv.swap_apply_right _ _
  let β : TypeARoot (r + 1) := ⟨(p α.val.1, p α.val.2), p.injective.ne α.property⟩
  have hβ : β = (typeASteinbergData r).opposite α := Subtype.ext (Prod.ext h₁ h₂)
  rw [hd'] at hconj
  change w a * transvectionPowerLift e hq α.property t * (w a)⁻¹ =
    typeARootPowerLift e hq β (-((a : F) ^ (-2 : ℤ)) * t) at hconj
  rw [hβ] at hconj
  exact hconj

include he hc hk in
/-- The canonical root lifts satisfy the two branches of the Steinberg presentation. -/
theorem typeARootPowerLift_satisfiesSteinberg :
    (typeASteinbergData r).SatisfiesSteinbergRelations (typeARootPowerLift e hq) := by
  refine ⟨fun α s t => ((transvectionPowerHom e hq hc hk he α.property).map_mul
    (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)).symm, ?_⟩
  change match (if r = 1 then SteinbergRank.one else .atLeastTwo) with
    | .one => _
    | .atLeastTwo => _
  split
  · exact typeARootPowerLift_rankOne e hq he hc hk
  · exact typeARootPowerLift_commutator e hq he hc hk

/-- The Steinberg projection lifts to any finite-exponent central extension of the special
linear group when the exponent is nonzero in the field. -/
noncomputable def typeASteinbergCoverHom : TypeASteinbergGroup r F →* W :=
  SteinbergGroup.evaluate (typeASteinbergData r) (typeARootPowerLift e hq)
    (typeARootPowerLift_satisfiesSteinberg e hq he hc hk)

@[simp]
theorem typeASteinbergCoverHom_rootGenerator (α : TypeARoot (r + 1)) (t : F) :
    typeASteinbergCoverHom e hq he hc hk (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) =
      typeARootPowerLift e hq α t :=
  SteinbergGroup.evaluate_rootGenerator _ _ _ _ _

theorem typeASteinbergCoverHom_projection : (q.comp (typeASteinbergCoverHom e hq he hc hk)) =
    typeASteinbergProjection r F := by
  apply SteinbergGroup.hom_ext
  intro α t
  rw [MonoidHom.comp_apply, typeASteinbergCoverHom_rootGenerator, typeARootPowerLift,
    transvectionPowerLift_projects e hq he, typeASteinbergProjection_rootGenerator]
  rfl

end Langlands.KazhdanPatterson
