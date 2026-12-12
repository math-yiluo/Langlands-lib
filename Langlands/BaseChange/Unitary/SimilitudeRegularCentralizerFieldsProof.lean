import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerFieldsExistence
import Langlands.Algebra.CentralSimple.SelfCentralizingSubfieldFinrank
import Langlands.Algebra.CentralSimple.UnitaryEmbeddingFixedField
import Langlands.Shimura.Unitary.SimilitudeCentralizerTrace

/-! # The fields in a regular similitude centralizer -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.TraceFormula
open scoped CategoryTheory.MonObj NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

section Cayley

variable {k A : Type} [Field k] [DivisionRing A] [CharZero A] [Algebra k A]
  (s : AlgebraInvolution k A)

private theorem skew_cayley (x : A) (hx : s x = -x) :
    ∃ a : s.unitary, ∀ b : A, Commute b (a.val : A) ↔ Commute b x := by
  have hu : 1 + x ≠ 0 := by
    intro h
    have h' : (1 : A) + -x = 0 := by
      simpa only [s.apply_add, s.apply_one, hx, s.apply_zero] using congrArg s h
    apply (two_ne_zero : (2 : A) ≠ 0)
    calc
      (2 : A) = (1 + x) + (1 + -x) := by
        rw [add_add_add_comm, add_neg_cancel, add_zero, one_add_one_eq_two]
      _ = 0 := by rw [h, h', zero_add]
  let u := Units.mk0 (1 + x) hu
  let v := s.units u
  let a := u * v⁻¹
  have hv : (v : A) = 1 - x := by
    change s (1 + x) = _
    rw [s.apply_add, s.apply_one, hx, sub_eq_add_neg]
  have huv : Commute u v := by
    apply Commute.units_of_val
    change Commute (1 + x) (v : A)
    rw [hv]
    exact (Commute.one_right (1 + x)).sub_right
      ((Commute.one_left x).add_left (Commute.refl x))
  have ha : a ∈ s.unitary := by
    change a = s.units a⁻¹
    simp only [a, mul_inv_rev, inv_inv, v, s.units_mul, s.units_inv, s.units_units]
    exact huv.inv_right.eq
  refine ⟨⟨a, ha⟩, fun b => ⟨?_, ?_⟩⟩
  · intro hb
    have hf : (a : A) + 1 = (2 : A) * ((v⁻¹ : Aˣ) : A) := by
      conv_lhs => rw [← v.mul_inv]
      change (u : A) * _ + (v : A) * _ = _
      rw [← add_mul, hv, show (u : A) = 1 + x from rfl, ← one_add_one_eq_two]
      abel_nf
    have h2 : Commute b (2 : A) := by
      rw [← one_add_one_eq_two]
      exact (Commute.one_right b).add_right (Commute.one_right b)
    have hc : Commute b ((2 : A) * ((v⁻¹ : Aˣ) : A)) := by
      rw [← hf]
      exact hb.add_right (Commute.one_right b)
    have hi := h2.inv_right₀.mul_right hc
    rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, Units.val_inv_eq_inv_val] at hi
    have hd := Commute.inv_right_iff₀.mp hi
    rw [hv] at hd
    simpa only [sub_sub_cancel] using (Commute.one_right b).sub_right hd
  · intro hb
    change Commute b ((u : A) * ((v⁻¹ : Aˣ) : A))
    rw [Units.val_inv_eq_inv_val, hv]
    exact ((Commute.one_right b).add_right hb).mul_right
      (((Commute.one_right b).sub_right hb).inv_right₀)

private theorem commute_of_skew_commute (q : A) (hq : q ≠ 0)
    (hcentral : ∀ x : A, Commute q x) (hskew : s q = -q)
    (h : ∀ x y : A, s x = -x → s y = -y → Commute x y) (x y : A) :
    Commute x y := by
  have hminus (z : A) : s (z - s z) = -(z - s z) := by
    rw [map_sub]
    exact (congrArg (s z - ·) (s.involutive z)).trans (neg_sub _ _).symm
  have hplus (z : A) : s (q * (z + s z)) = -(q * (z + s z)) := by
    rw [s.apply_mul, s.apply_add, s.apply_apply, hskew, mul_neg, add_comm (s z),
      ← (hcentral (z + s z)).eq]
  have extend (z w : A) (hm : Commute (z - s z) w)
      (hp : Commute (q * (z + s z)) w) : Commute z w := by
    have hz := (hcentral w).inv_left₀.mul_left hp
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hz
    have ht : (z - s z) + (z + s z) = (2 : A) * z := by
      rw [two_mul]
      abel
    have htwo : Commute (2 : A) w := by
      rw [← one_add_one_eq_two]
      exact (Commute.one_left w).add_left (Commute.one_left w)
    have hsum : Commute ((2 : A) * z) w := ht ▸ hm.add_left hz
    have hc := htwo.inv_left₀.mul_left hsum
    rwa [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at hc
  have skew_right (z w : A) (hw : s w = -w) : Commute z w :=
    extend z w (h _ _ (hminus z) hw) (h _ _ (hplus z) hw)
  exact (extend y x (skew_right x _ (hminus y)).symm (skew_right x _ (hplus y)).symm).symm

end Cayley

section RationalPoints

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {v : Langlands.Global.FinitePlace k}
  {g x y : RationalGroupPoints k G} {elliptic : Bool}

private def isRegularRationalAt (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (v : Langlands.Global.FinitePlace k) (elliptic : Bool) (g : RationalGroupPoints k G) : Prop :=
  IsSimilitudeRegularAt i v elliptic (atPlace k G (.inr v) (rational k G g))

private theorem rationalCentralizingPoints_commute
    (hg : isRegularRationalAt i v elliptic g)
    (hx : Commute x g) (hy : Commute y g) : Commute x y := by
  rcases hg with ⟨_, T, t, ⟨_, _, htest⟩, _⟩
  let F := FiniteCompletion k v
  let e := affinePointsBaseChangeMulEquiv k F F G
  let loc := e.toMonoidHom.comp ((atPlace k G (.inr v)).toMonoidHom.comp (rational k G))
  have hh := htest (CommAlgCat.of F F)
  rw [show CommAlgCat.ofHom (Algebra.ofId F F) = 𝟙 (CommAlgCat.of F F) from rfl,
    GroupScheme.affinePointMap_id, MonoidHom.id_apply] at hh
  change _ = twistedCentralizer (MonoidHom.id _) (loc g) at hh
  have mem (z : RationalGroupPoints k G) (hz : Commute z g) : loc z ∈
      (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F F)).range := by
    rw [hh, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
    exact (hz.map loc).eq
  obtain ⟨a, ha⟩ := mem x hx
  obtain ⟨b, hb⟩ := mem y hy
  have hloc : Function.Injective loc := by
    intro r r' h
    have h' := e.injective h
    apply G.affinePointEvaluation_injective (CommAlgCat.of k k)
    funext c
    have he := congrArg (fun z => G.affinePointEvaluation (placeCompletion k (.inr v)) z c) h'
    change G.affinePointEvaluation (placeCompletion k (.inr v))
      (atPlace k G (.inr v) (rational k G r)) c =
      G.affinePointEvaluation (placeCompletion k (.inr v))
        (atPlace k G (.inr v) (rational k G r')) c at he
    have eval (z : RationalGroupPoints k G) :
        G.affinePointEvaluation (CommAlgCat.of k (Adeles k)) (rational k G z) c =
          algebraMap k (Adeles k) (G.affinePointEvaluation (CommAlgCat.of k k) z c) :=
      G.affinePointEvaluation_map (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))) z c
    rw [atPlace_evaluation, atPlace_evaluation, eval, eval] at he
    apply (algebraMap k (FiniteCompletion k v)).injective
    exact he
  apply hloc
  rw [_root_.map_mul, _root_.map_mul, ← ha, ← hb]
  exact ((Commute.all a b).map (GroupScheme.affinePointsTarget T.toGrp t
    (CommAlgCat.of F F))).eq

end RationalPoints

section Centralizer

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s

private def rationalSimilitudesEquiv : RationalGroupPoints k G ≃* (s).similitudes :=
  (SchemeModel.affinePointsEquiv D.basis s (CommAlgCat.of k k)).trans (s).basePointsEquiv.symm

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem similitudeCentralizer_mul_comm
    (g : RationalGroupPoints k G)
    (hg : @isRegularRationalAt k _ _ G (SchemeModel.scalarTorus D.basis s) D.v₁ true g) :
    ∀ x y : (s).similitudeCentralizerAlgebra (rationalSimilitudesEquiv D g),
      x * y = y * x := by
  intro x y
  let gB := rationalSimilitudesEquiv D g
  let C := (s).similitudeCentralizerAlgebra gB
  let r := (s).similitudeCentralizerInvolution gB
  let : IsSimpleRing B := D.simple
  let : DivisionRing B := DivisionRing.ofIsUnitOrEqZero fun z =>
    (eq_or_ne z 0).elim Or.inr fun hz => Or.inl (D.division z hz)
  let : DivisionRing C := (s).similitudeCentralizerDivisionRing gB
  let : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  obtain ⟨m, hm⟩ : ∃ m : M, cmConjugation k M m ≠ m := by
    by_contra! h
    exact cmConjugation_ne_one k M (AlgEquiv.ext h)
  let q : C := ⟨algebraMap M B (m - cmConjugation k M m),
    ((s).mem_similitudeCentralizerAlgebra_iff gB _).mpr (Algebra.commutes _ _).symm⟩
  have hq : q ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    exact (sub_ne_zero.mpr hm.symm) ((algebraMap M B).injective (hv.trans (map_zero _).symm))
  have hqcentral (z : C) : Commute q z := by
    exact Subtype.ext (Algebra.commutes (m - cmConjugation k M m) z.val)
  have hqskew : r q = -q := by
    apply Subtype.ext
    change s (algebraMap M B _) = -algebraMap M B _
    rw [D.involution.onCenter, map_sub, cmConjugation_involutive k M, ← neg_sub, map_neg, map_sub]
  refine commute_of_skew_commute r q hq hqcentral hqskew (fun a b ha hb => ?_) x y
  obtain ⟨u, hu⟩ := skew_cayley r a ha
  obtain ⟨v, hv⟩ := skew_cayley r b hb
  let f : Cˣ →* Bˣ := Units.map (C).val.toMonoidHom
  let incl (w : (r).unitary) : (s).similitudes := (s).unitaryInclusion
    ⟨f w.val, ((s).mem_unitary_iff _).mpr
      (congrArg Subtype.val (((r).mem_unitary_iff _).mp w.property))⟩
  have hc (w : (r).unitary) : Commute
      ((rationalSimilitudesEquiv D).symm (incl w)) g := by
    apply (rationalSimilitudesEquiv D).injective
    rw [_root_.map_mul, _root_.map_mul, MulEquiv.apply_symm_apply]
    apply (s).underlyingUnit_injective (algebraMap k B).injective
    apply Units.ext
    exact (((s).mem_similitudeCentralizerAlgebra_iff gB _).mp w.val.val.property).symm.eq
  have huv := rationalCentralizingPoints_commute hg (hc u) (hc v)
  have hab : Commute (u.val : C) (v.val : C) := by
    apply Subtype.ext
    have h := (huv.map (rationalSimilitudesEquiv D)).map (s).underlyingUnit
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
    exact congrArg Units.val h.eq
  exact ((hu b).mp (((hv (u.val : C)).mp hab).symm)).symm

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The centralizer field and its involution-fixed field in the division datum. -/
theorem similitudeRegularCentralizerFieldsExistence :
    SimilitudeRegularCentralizerFieldsExistence D := by
  classical
  intro g hg
  let gB := rationalSimilitudesEquiv D g
  let C := (s).similitudeCentralizerAlgebra gB
  let P := ↥C
  let : IsSimpleRing B := D.simple
  let : DivisionRing B := DivisionRing.ofIsUnitOrEqZero fun z =>
    (eq_or_ne z 0).elim Or.inr fun hz => Or.inl (D.division z hz)
  let : Field P :=
    { (s).similitudeCentralizerDivisionRing gB with
      mul_comm := similitudeCentralizer_mul_comm D g hg }
  let mP : M →+* P := (algebraMap M B).codRestrict C fun m =>
    ((s).mem_similitudeCentralizerAlgebra_iff gB _).mpr (Algebra.commutes m _).symm
  let : Algebra M P := mP.toAlgebra
  let : IsScalarTower k M P := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply k M B x)
  let iP : P →ₐ[M] B := { C.val.toRingHom with commutes' := fun _ => rfl }
  let : Algebra.IsCentral M B := D.central
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : FiniteDimensional M P := FiniteDimensional.of_injective iP.toLinearMap Subtype.val_injective
  have hMP : Module.finrank M P = n := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change Module.finrank M P ^ 2 = n ^ 2
    rw [← D.degree]
    apply finrank_sq_of_centralizer_le iP
    intro b hb
    let gP : P := ⟨(s).underlyingUnit gB, ((s).mem_similitudeCentralizerAlgebra_iff gB _).mpr
      (Commute.refl _)⟩
    exact ⟨⟨b, ((s).mem_similitudeCentralizerAlgebra_iff gB _).mpr (hb gP)⟩, rfl⟩
  let r := (s).similitudeCentralizerInvolution gB
  let sP : FirstKindInvolution k P :=
    { toLinearMap := r.linear
      map_one' := r.apply_one
      map_mul' := r.apply_mul
      involutive' := r.involutive }
  have hM : cmConjugation k M = conjugation k M :=
    conjugation_unique k M _ (cmConjugation_ne_one k M)
  have hCM (m : M) : sP (algebraMap M P m) = algebraMap M P (conjugation k M m) := by
    apply Subtype.ext
    change s (algebraMap M B m) = algebraMap M B (conjugation k M m)
    rw [D.involution.onCenter, hM]
  let : FiniteDimensional k M := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two k M]
    decide)
  let : FiniteDimensional k P := Module.Finite.trans M P
  let : NumberField P := NumberField.of_module_finite k P
  let K := unitaryEmbeddingFixedField sP
  let : NumberField K := NumberField.of_intermediateField K
  let : FiniteDimensional k K := FiniteDimensional.left k K P
  let : FiniteDimensional K P := FiniteDimensional.right k K P
  let : Module.Free k K := Module.Free.of_divisionRing k K
  let : Module.Free K P := Module.Free.of_divisionRing K P
  have nonfixed : ∃ x : P, sP x ≠ x := by
    by_contra! h
    apply conjugation_ne_one k M
    ext m
    exact (algebraMap M P).injective ((hCM m).symm.trans (h (algebraMap M P m)))
  let : Algebra.IsQuadraticExtension K P :=
    ⟨unitaryEmbeddingFixedField_finrank sP nonfixed⟩
  let e : M ⊗[k] K ≃ₐ[M] P := unitaryEmbeddingFixedFieldTensorEquiv sP hCM
  have eFixed (x : K) : e ((1 : M) ⊗ₜ[k] x) = algebraMap K P x := by
    rw [unitaryEmbeddingFixedFieldTensorEquiv_tmul, _root_.map_one, one_mul]
    rfl
  have hp : Algebra.IsPushout k M K P := by
    let : Algebra K (M ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    apply Algebra.IsPushout.of_equiv e
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply]
    change e (algebraMap K (M ⊗[k] K) x) = _
    rw [Algebra.TensorProduct.right_algebraMap_apply]
    exact eFixed x
  have hrank : Module.finrank k K = n := by
    rw [← Module.finrank_baseChange (R := M) (S := k), e.toLinearEquiv.finrank_eq, hMP]
  let comp := (Algebra.TensorProduct.comm k K M).trans (e.restrictScalars k)
  have fixed (x : P) : sP x = x ↔ x ∈ Set.range (algebraMap K P) := by
    rw [← mem_unitaryEmbeddingFixedField sP]
    refine ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.property
  let t : P ≃ₐ[K] P :=
    { toFun := sP
      invFun := sP
      left_inv := sP.apply_apply
      right_inv := sP.apply_apply
      map_mul' := fun x y => (sP.map_mul x y).trans (mul_comm _ _)
      map_add' := sP.map_add
      commutes' := fun x => (mem_unitaryEmbeddingFixedField sP x).mp x.property }
  have ht : t ≠ 1 := fun h =>
    nonfixed.elim fun x hx => hx (DFunLike.congr_fun h x)
  have norm (x : P) : sP x * x = algebraMap K P (Algebra.norm K x) := by
    rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ K P,
      ← conjugation_unique K P t ht]
    exact (mul_comm (sP x) x).trans
      (Finset.prod_pair (f := fun a : P ≃ₐ[K] P => a x) (Ne.symm ht)).symm
  refine ⟨K, P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hp, ⟨?_⟩⟩
  refine
    { rank := hrank
      compositum := comp
      fromFixed := eFixed
      fromCM := fun x => ?_
      centralizer := AlgEquiv.refl
      centralizerCM := fun _ => rfl
      involutionFixed := fun x => ?_
      involutionNorm := fun x => ?_ }
  · change e (x ⊗ₜ[k] (1 : K)) = algebraMap M P x
    rw [unitaryEmbeddingFixedFieldTensorEquiv_tmul]
    exact mul_one _
  · exact ⟨fun h => (fixed x).mp (Subtype.ext h),
      fun h => congrArg Subtype.val ((fixed x).mpr h)⟩
  · exact congrArg Subtype.val (norm x)

end Centralizer

end Langlands.BaseChange.Unitary
