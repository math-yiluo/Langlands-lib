import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.BaseChange.LeviClassSystem

/-! # A torus neighbourhood meeting each regular conjugacy class at most once -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.WeylTorus

open Langlands.JacquetLanglands Langlands.QuotientIntegration Set _root_.Topology

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  [T2Space (GeneralLinear n F)]

/-- Every regular point of a rational maximal torus has an open torus
neighbourhood in which each ambient conjugacy class has at most one point. -/
theorem exists_isOpen_regularPoint_conjugacy_injective
    (T : WeylTorus F n) (t : T.regularPoints) :
    ∃ U : Set T.regularPoints, t ∈ U ∧ IsOpen U ∧
      ∀ a ∈ U, ∀ b ∈ U, IsConj a.val.val b.val.val → a = b := by
  classical
  let N := Subgroup.normalizer (T.val : Set (GeneralLinear n F))
  let e : T.RationalWeylGroup := QuotientGroup.mk (1 : N)
  let I := {q : T.RationalWeylGroup // q ≠ e}
  let : Finite T.RationalWeylGroup := T.finite_rationalWeylGroup
  have hcomm (s : T.regularPoints) (x : GeneralLinear n F) :
      Commute x s.val.val ↔ x ∈ T.val := by
    have h' := SetLike.ext_iff.mp (T.glCentralizer_eq_of_regularPoint s) x
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at h'
    exact h'
  have hfix (s : T.regularPoints) (x : GeneralLinear n F) :
      x * s.val.val * x⁻¹ = s.val.val ↔ x ∈ T.val := by
    rw [← hcomm]
    constructor
    · intro h
      change x * s.val.val = s.val.val * x
      calc
        x * s.val.val = (x * s.val.val * x⁻¹) * x := (inv_mul_cancel_right _ x).symm
        _ = _ := congrArg (· * x) h
    · intro h
      rw [h.eq]
      exact mul_inv_cancel_right _ x
  let act (x : N) (s : T.regularPoints) : T.regularPoints :=
    ⟨⟨x.val * s.val.val * x.val⁻¹,
      (Subgroup.mem_normalizer_iff.mp x.property s.val.val).mp s.val.property⟩,
      by
        show IsRegularSemisimple (x.val * s.val.val * x.val⁻¹)
        simpa only [inv_inv] using isRegularSemisimple_conj s.property x.val⁻¹⟩
  have hact (x : N) : Continuous (act x) := by
    have hc : Continuous (fun s : T.regularPoints => x.val * s.val.val * x.val⁻¹) :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const)
    exact (hc.subtype_mk _).subtype_mk _
  let rep (q : I) : N := q.val.out
  have hne (q : I) : t ≠ act (rep q) t := by
    intro ht
    have ht' : (rep q).val * t.val.val * (rep q).val⁻¹ = t.val.val :=
      congrArg (fun s : T.regularPoints => s.val.val) ht.symm
    have hmem := (hfix t (rep q).val).mp ht'
    apply q.property
    rw [← Quotient.out_eq' q.val]
    apply QuotientGroup.eq.mpr
    change (rep q).val⁻¹ * (1 : GeneralLinear n F) ∈ T.val
    rw [mul_one]
    exact T.val.inv_mem hmem
  choose A B hAo hBo htA htB hAB using fun q : I => t2_separation (hne q)
  let U := ⋂ q : I, A q ∩ act (rep q) ⁻¹' B q
  have htU : t ∈ U := mem_iInter.mpr fun q => ⟨htA q, htB q⟩
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun q => (hAo q).inter ((hBo q).preimage (hact (rep q)))
  refine ⟨U, htU, hU, ?_⟩
  intro a ha b hb hc
  obtain ⟨x, hxb⟩ := isConj_iff.mp hc
  have hxN : x ∈ N := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    rw [← hcomm a, ← hcomm b, ← hxb]
    exact (Commute.conj_iff (a := z) (b := a.val.val) x).symm
  let xN : N := ⟨x, hxN⟩
  let q : T.RationalWeylGroup := QuotientGroup.mk xN
  by_cases hq : q = e
  · have hxT : x ∈ T.val := by
      have h := QuotientGroup.eq.mp hq.symm
      change (1 : GeneralLinear n F)⁻¹ * x ∈ T.val at h
      simpa only [inv_one, one_mul] using h
    exact Subtype.ext (Subtype.ext (((hfix a x).mpr hxT).symm.trans hxb))
  · let i : I := ⟨q, hq⟩
    have hm : (rep i).val⁻¹ * x ∈ T.val := by
      change (rep i)⁻¹ * xN ∈ T.val.subgroupOf N
      apply QuotientGroup.eq.mp
      exact Quotient.out_eq' q
    have hsame : b = act (rep i) a := by
      apply Subtype.ext
      apply Subtype.ext
      have h := (hfix a ((rep i).val⁻¹ * x)).mpr hm
      have h' := congrArg (fun z => (rep i).val * z * (rep i).val⁻¹) h
      change b.val.val = (rep i).val * a.val.val * (rep i).val⁻¹
      rw [← hxb]
      convert h' using 1 <;> group
    have haB : act (rep i) a ∈ B i := (mem_iInter.mp ha i).2
    have hbA : b ∈ A i := (mem_iInter.mp hb i).1
    exact ((disjoint_left.mp (hAB i)) hbA (hsame.symm ▸ haB)).elim

variable {T : WeylTorus F n} {U : Set T.regularPoints}

/-- Once a torus slice separates conjugacy classes, the Weyl map on the
product with the full centralizer quotient is injective. -/
theorem injOn_ordinaryOrbitMap_of_conjugacy_injective
    (hU : ∀ a ∈ U, ∀ b ∈ U, IsConj a.val.val b.val.val → a = b) :
    InjOn T.ordinaryOrbitMap (univ ×ˢ U) := by
  intro p hp q hq he
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  have ha : a ∈ U := hp.2
  have hb : b ∈ U := hq.2
  clear hp hq
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      change x⁻¹ * a.val.val * x = y⁻¹ * b.val.val * y at he
      have hconj : (y * x⁻¹) * a.val.val * (y * x⁻¹)⁻¹ = b.val.val := by
        calc
          _ = y * (x⁻¹ * a.val.val * x) * y⁻¹ := by group
          _ = b.val.val := by rw [he]; group
      have hab := hU a ha b hb (isConj_iff.mpr ⟨y * x⁻¹, hconj⟩)
      subst b
      refine Prod.ext ?_ rfl
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change y * x⁻¹ ∈ T.val
      rw [← T.glCentralizer_eq_of_regularPoint a, glCentralizer_eq_centralizer,
        Subgroup.mem_centralizer_singleton_iff]
      change (y * x⁻¹) * a.val.val = a.val.val * (y * x⁻¹)
      calc
        _ = ((y * x⁻¹) * a.val.val * (y * x⁻¹)⁻¹) * (y * x⁻¹) := by group
        _ = _ := congrArg (· * (y * x⁻¹)) hconj

end Langlands.BaseChange.WeylTorus
