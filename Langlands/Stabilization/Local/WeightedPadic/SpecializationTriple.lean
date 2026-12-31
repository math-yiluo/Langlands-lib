import Langlands.Algebra.LieAutomorphismJordan
import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Algebra.JacobsonMorozov
import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.GroupScheme.Unipotent.NilpotentExpLog
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.FieldTheory.Separable

/-! # The unipotent part of a Lie automorphism and an invariant triple -/

noncomputable section
open LieAlgebra Module Langlands.Algebra Langlands.LinearAlgebra
open Langlands.GroupScheme.Unipotent
open scoped TensorProduct
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
theorem uexp_extend {A : Type*} [Ring A] [Algebra k A] {a : A} {d m : ℕ}
    (h : a ^ d = 0) (hm : d ≤ m) : uexp k m a = uexp k d a := by
  symm
  refine Finset.sum_subset (Finset.range_mono hm) fun i _ hi => ?_
  rw [pow_eq_zero_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)) h, smul_zero]

omit [CharZero k] in
private theorem log_intertwines {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {a : End k V} {b : End k W} (f : V →ₗ[k] W)
    (h : ∀ x, b (f x) = f (a x)) (n : ℕ) (x : V) :
    ulog k n b (f x) = f (ulog k n a x) := by
  have hp (i : ℕ) : ((b - 1) ^ i) (f x) = f (((a - 1) ^ i) x) := by
    induction i with
    | zero => simp
    | succ i ih => simp only [pow_succ', End.mul_apply, ih, LinearMap.sub_apply,
        End.one_apply, h, map_sub]
  simp only [ulog, LinearMap.sum_apply, LinearMap.smul_apply, hp, map_sum, map_smul]

variable {L : Type*} [LieRing L] [LieAlgebra k L]
local notation "R" => End.rTensorAlgHom k L L
local notation "T" => End.lTensorAlgHom k L L

private theorem log_derivation (u : L ≃ₗ⁅k⁆ L) {d : ℕ}
    (hu : (u.toLinearEquiv.toLinearMap - 1) ^ d = 0) :
    ∃ D : LieDerivation k L L, D.toLinearMap = ulog k d u.toLinearEquiv.toLinearMap := by
  let U := u.toLinearEquiv.toLinearMap
  let D := ulog k d U
  have hD : D ^ d = 0 := ulog_pow hu
  have hc : Commute (R D) (T D) := by
    change (D.rTensor L).comp (D.lTensor L) = (D.lTensor L).comp (D.rTensor L)
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hn : IsNilpotent D := ⟨d, hD⟩
  obtain ⟨j, hj⟩ := hc.isNilpotent_add (hn.map R) (hn.map T)
  let m := max d j
  have hm := pow_eq_zero_of_le (show d ≤ m from le_max_left _ _) hD
  have hm' := pow_eq_zero_of_le (show j ≤ m from le_max_right _ _) hj
  have he : uexp k m D = U := (uexp_extend hD (le_max_left d j)).trans (uexp_ulog hu)
  have he' : uexp k m (R D + T D) = R U * T U := by
    rw [uexp_add_of_commute hc (by rw [← map_pow, hm, map_zero])
      (by rw [← map_pow, hm, map_zero]) hm', ← map_uexp, ← map_uexp, he]
  let B : L ⊗[k] L →ₗ[k] L := TensorProduct.lift (ad k L).toLinearMap
  have hB : U.comp B = B.comp (R U * T U) := by
    apply TensorProduct.ext'
    intro x y
    exact u.map_lie x y
  refine ⟨⟨D, fun x y => ?_⟩, rfl⟩
  have h := log_intertwines (a := R U * T U) (b := U) B (LinearMap.congr_fun hB) m (x ⊗ₜ[k] y)
  rw [← he', ulog_uexp hm', ← he, ulog_uexp hm] at h
  change D ⁅x, y⁆ = B (D x ⊗ₜ[k] y + x ⊗ₜ[k] D y) at h
  rw [map_add] at h
  change D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆
  rw [sub_eq_add_neg, lie_skew (D x) y]
  exact h.trans (add_comm _ _)

variable [FiniteDimensional k L]
local notation "S" => derivedSeries k L 1
local notation "Z" => center k L

open Polynomial in
private theorem unipotent_fixes_periodic (e : L ≃ₗ⁅k⁆ L) {n : ℕ} (hn : 0 < n)
    {x : L} (hx : (e.toLinearEquiv.toLinearMap ^ n) x = x) : unipotentLieAutomorphism e x = x := by
  let A := e.toLinearEquiv.toLinearMap
  let p := LinearMap.ker (A ^ n - 1)
  have hp : ∀ y ∈ p, A y ∈ p := by
    intro y hy
    change (A ^ n) y - y = 0 at hy
    change (A ^ n) (A y) - A y = 0
    rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply, sub_eq_zero.mp hy, sub_self]
  let F : End k p := A.restrict hp
  have hF : F ^ n = 1 := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (((A.restrict hp) ^ n) y : L) = (y : L)
    rw [End.pow_restrict]
    exact sub_eq_zero.mp (show (A ^ n) (y : L) - (y : L) = 0 from y.2)
  have hs : F.IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - C 1)
    · exact (separable_X_pow_sub_C (1 : k) (by exact_mod_cast hn.ne') one_ne_zero).squarefree
    · simp [hF]
  have hJ : jordanSemisimplePart F = F :=
    jordanSemisimplePart_eq_of_decomposition F 0 F (by simp) hs (Commute.zero_left _) (zero_add _).symm
  have ht : A.comp p.subtype = p.subtype.comp F := rfl
  have hc := LinearMap.congr_fun (jordanSemisimplePart_intertwines p.subtype ht)
    (⟨x, sub_eq_zero.mpr hx⟩ : p)
  rw [hJ] at hc
  have hS : semisimpleLieAutomorphism e x = e x := hc
  exact (semisimpleLieAutomorphism e).injective
    (((semisimpleLieAutomorphism e).apply_symm_apply (e x)).trans hS.symm)

section Reductive
variable [IsKilling k (L ⧸ center k L)]
omit [CharZero k] in
private theorem exists_derived_ad_eq_of_annihilates_center (D : LieDerivation k L L)
    (hD : ∀ x ∈ Z, D x = 0) : ∃ X : S, ad k L (X : L) = D.toLinearMap := by
  have hl (x y : L) : ⁅x, y⁆ ∈ S := by
    change ⁅x, y⁆ ∈ ((S : LieSubalgebra k L).toSubmodule)
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  have hP : (S).toSubmodule ≤ (S).toSubmodule.comap D.toLinearMap := by
    have h : Submodule.span k {⁅x, y⁆ | (x : L) (y : L)} ≤
        (S).toSubmodule.comap D.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      change D ⁅x, y⁆ ∈ S
      rw [D.apply_lie_eq_add]
      exact (S).add_mem (hl x (D y)) (hl (D x) y)
    rwa [← coe_derivedSeries_one_eq] at h
  let D₀ : LieDerivation k S S :=
    ⟨D.toLinearMap.restrict (fun _ hx => hP hx), fun x y => Subtype.ext (D.leibniz' x y)⟩
  let : IsKilling k S := (derivedCenterQuotientEquiv (K := k) (L := L)).symm.isKilling
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad D₀
  refine ⟨X, LinearMap.ext fun y => ?_⟩
  let e := centerProdDerivedEquiv (K := k) (L := L)
  obtain ⟨⟨z, s⟩, rfl⟩ := e.surjective y
  have he : e (z, s) = (z : L) + (s : L) := centerProdDerivedEquiv_apply z s
  change (ad k L (X : L)) (e (z, s)) = D.toLinearMap (e (z, s))
  rw [he, map_add, map_add]
  have hz : (ad k L (X : L)) (z : L) = 0 := z.2 (X : L)
  have hDz : D.toLinearMap (z : L) = 0 := hD z z.2
  have hs : (ad k L (X : L)) (s : L) = D.toLinearMap (s : L) := by
    have h := congrArg (fun A : LieDerivation k S S => (A s : L)) hX
    change (↑((LieDerivation.ad k S X) s) : L) = ↑(D₀ s) at h
    rw [LieDerivation.ad_apply_apply] at h
    exact h
  simpa only [hz, hDz, zero_add] using hs

omit [CharZero k] in
private theorem lieEquiv_apply_eq_self_of_commute_ad (e : L ≃ₗ⁅k⁆ L) (X : S)
    (h : Commute e.toLinearEquiv.toLinearMap (ad k L (X : L))) :
    e (X : L) = X := by
  have hZ : e (X : L) - X ∈ Z := by
    apply (LieModule.mem_maxTrivSubmodule k L L _).mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    have hc : e ⁅(X : L), z⁆ = ⁅(X : L), e z⁆ := LinearMap.congr_fun h.eq z
    change ⁅e z, e (X : L) - (X : L)⁆ = 0
    rw [← lie_skew, sub_lie, ← e.map_lie, hc, sub_self, neg_zero]
  have hS : e (X : L) - X ∈ S := (S).sub_mem
    (LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1
      (LieIdeal.mem_map (f := e.toLieHom) X.2)) X.2
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := k) (L := L)).disjoint) _ hZ hS)

end Reductive

private theorem fixed_projection (s : L ≃ₗ⁅k⁆ L) (hs : End.IsSemisimple s.toLinearEquiv.toLinearMap) :
    ∃ P : End k L, (∀ x, s (P x) = P x) ∧ (∀ x, s x = x → P x = x) ∧
      ∀ x, s x = x → ∀ y, P ⁅x, y⁆ = ⁅x, P y⁆ := by
  let B := s.toLinearEquiv.toLinearMap - 1
  have hB : IsCompl B.ker B.range := isCompl_ker_range_of_isSemisimple
    (End.IsSemisimple.sub_of_commute (Commute.one_right _) hs End.isSemisimple_id)
  let P := B.ker.projection B.range hB
  have hP (x : L) (hx : s x = x) : P x = x :=
    Submodule.projection_apply_of_mem_left hB (sub_eq_zero.mpr hx)
  refine ⟨P, fun x => sub_eq_zero.mp (show B (P x) = 0 from
    Submodule.projection_apply_mem hB x), hP, ?_⟩
  intro x hx y
  have hy : y ∈ B.ker ⊔ B.range := hB.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨v, hv, w, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
  have hv' : s v = v := sub_eq_zero.mp hv
  have hz : ⁅x, B z⁆ = B ⁅x, z⁆ := by
    change ⁅x, s z - z⁆ = s ⁅x, z⁆ - ⁅x, z⁆
    rw [lie_sub, s.map_lie, hx]
  have h0 (a : L) : P (B a) = 0 := Submodule.projection_apply_of_mem_right hB ⟨a, rfl⟩
  rw [lie_add, hz, map_add, map_add, hP _ hv', hP _ (by rw [s.map_lie, hx, hv']),
    h0, h0, add_zero, add_zero]

private theorem fixed_triple (s : L ≃ₗ⁅k⁆ L) (hs : End.IsSemisimple s.toLinearEquiv.toLinearMap)
    (e : L) (he : e ≠ 0) (hn : IsNilpotent (ad k L e)) (hse : s e = e)
    (htr : ∃ h f : L, IsSl2Triple h e f) :
    ∃ h f : L, IsSl2Triple h e f ∧ s f = f := by
  obtain ⟨P, hfix, hP, hlie⟩ := fixed_projection s hs
  obtain ⟨h, f, ht⟩ := htr
  have hhe : ⁅P h, e⁆ = (2 : k) • e := by
    rw [← lie_skew, ← hlie _ hse, ← lie_skew e h, ht.lie_h_e_smul k, map_neg, map_smul,
      hP _ hse, neg_neg]
  obtain ⟨g, hg⟩ := exists_isSl2Triple_of_euler_mem_ad_range he hn hhe
    ⟨P f, (hlie _ hse f).symm.trans (congrArg P ht.lie_e_f)⟩
  refine ⟨P h, P g, ⟨hg.h_ne_zero, ?_, hg.lie_h_e_nsmul, ?_⟩, hfix _⟩
  · rw [← hlie _ hse, hg.lie_e_f, hP _ (hfix h)]
  · rw [← hlie _ (hfix h), hg.lie_h_f_nsmul, map_neg, map_nsmul]

/-- Either the given automorphism is semisimple, or its unipotent factor is
`exp(ad e)` with `e` in a triple fixed by its semisimple factor. -/
theorem jordan_triple (a : L ≃ₗ⁅k⁆ L) (hred : radical k L = Z)
    (hper : ∀ x ∈ Z, ∃ n : ℕ, 0 < n ∧ (a.toLinearEquiv.toLinearMap ^ n) x = x) :
    End.IsSemisimple a.toLinearEquiv.toLinearMap ∨
    ∃ (s : L ≃ₗ⁅k⁆ L) (h e f : L) (d : ℕ), End.IsSemisimple s.toLinearEquiv.toLinearMap ∧
      IsSl2Triple h e f ∧ s e = e ∧ s f = f ∧ (ad k L e) ^ d = 0 ∧
      a.toLinearEquiv.toLinearMap = s.toLinearEquiv.toLinearMap * uexp k d (ad k L e) := by
  let A := a.toLinearEquiv.toLinearMap
  let s := semisimpleLieAutomorphism a
  let u := unipotentLieAutomorphism a
  let U := u.toLinearEquiv.toLinearMap
  have hs : End.IsSemisimple s.toLinearEquiv.toLinearMap :=
    (jordanSemisimplePart_properties A).2.2.1
  obtain ⟨d, hd⟩ := isNilpotent_unipotentLieAutomorphism_sub_one a
  obtain ⟨D, hD⟩ := log_derivation u hd
  have hz (x : L) (hx : x ∈ Z) : D x = 0 := by
    obtain ⟨n, hn, hx'⟩ := hper x hx
    have hux : (u.toLinearEquiv.toLinearMap - 1) x = 0 := sub_eq_zero.mpr (unipotent_fixes_periodic a hn hx')
    change D.toLinearMap x = 0
    rw [hD, ulog, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    cases i with
    | zero => simp
    | succ i => simp only [pow_succ, LinearMap.smul_apply, End.mul_apply, hux, map_zero, smul_zero]
  let : IsKilling k (L ⧸ center k L) := isKilling_centerQuotient hred
  obtain ⟨E, hE⟩ := exists_derived_ad_eq_of_annihilates_center D hz
  let e : L := E
  have hnil : ad k L e ^ d = 0 := by rw [show ad k L e = _ from hE, hD]; exact ulog_pow hd
  have heq : A = s.toLinearEquiv.toLinearMap * uexp k d (ad k L e) := by
    rw [show ad k L e = _ from hE, hD, uexp_ulog hd]
    exact (semisimpleLieAutomorphism_mul_unipotentLieAutomorphism a).symm
  by_cases he : e = 0
  · left
    have hU : U = 1 := by
      have hl : ulog k d U = 0 := hD.symm.trans (hE.symm.trans (by rw [show (E : L) = 0 from he, map_zero]))
      calc
        U = uexp k d (ulog k d U) := (uexp_ulog hd).symm
        _ = uexp k d (ulog k d (1 : End k L)) := by rw [hl, ulog_one]
        _ = 1 := uexp_ulog (by rw [sub_self]; cases d with
          | zero => simpa using hd
          | succ d => exact zero_pow d.succ_ne_zero)
    have hA : A = s.toLinearEquiv.toLinearMap :=
      (semisimpleLieAutomorphism_mul_unipotentLieAutomorphism a).symm.trans
        (show s.toLinearEquiv.toLinearMap * U = _ by rw [hU, mul_one])
    change End.IsSemisimple A
    rwa [hA]
  right
  have hc : Commute A (ad k L e) := by
    rw [show ad k L e = _ from hE, hD]
    exact Commute.sum_right _ _ _ fun i _ =>
      (((commute_unipotentLieAutomorphism a).sub_right (Commute.one_right A)).pow_right i).smul_right _
  have ha : a e = e := lieEquiv_apply_eq_self_of_commute_ad a E hc
  have hue : u e = e := unipotent_fixes_periodic a (n := 1) (by decide) (by rw [pow_one]; exact ha)
  have hse : s e = e := by
    have : s (u e) = a e := s.apply_symm_apply _
    rwa [hue, ha] at this
  let : IsKilling k S := isKilling_derived_of_radical_eq_center hred
  have hnil' : IsNilpotent (ad k S E) := by
    refine ⟨d, LinearMap.ext fun y => Subtype.ext ?_⟩
    have h := LieSubalgebra.coe_ad_pow k L (S : LieSubalgebra k L) E y d
    rw [hnil] at h
    exact h
  obtain ⟨h, f, ht⟩ := jacobsonMorozov (k := k) E (fun h => he (congrArg Subtype.val h)) hnil'
  have ht' : IsSl2Triple (h : L) e (f : L) :=
    ⟨fun h0 => ht.h_ne_zero (Subtype.ext h0), congrArg Subtype.val ht.lie_e_f,
      congrArg Subtype.val ht.lie_h_e_nsmul, congrArg Subtype.val ht.lie_h_f_nsmul⟩
  obtain ⟨H, F, htr, hsF⟩ := fixed_triple s hs e he ⟨d, hnil⟩ hse ⟨_, _, ht'⟩
  exact ⟨s, H, e, F, d, hs, htr, hse, hsF, hnil, heq⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization
