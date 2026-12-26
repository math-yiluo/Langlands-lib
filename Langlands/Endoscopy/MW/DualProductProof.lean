import Langlands.Endoscopy.MW.DualProduct
import Langlands.BaseChange.TwistedCharacter.SemilinearDegeneration
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Tactic.Group

/-! # Construction of the dual endoscopic product -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

namespace DualProduct

open Polynomial in
open scoped Matrix.Norms.L2Operator in
private theorem normal_semisimple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : IsStarNormal A) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  classical
  let S := (Matrix.finite_spectrum A).toFinset
  let p : ℂ[X] := ∏ z ∈ S, (X - C z)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => e)
  have he : aeval A p = 0 := by
    rw [← cfc_polynomial p A h, ← cfc_const_zero ℂ A]
    apply cfc_congr
    intro x hx
    have hx' : x ∈ S := Set.Finite.mem_toFinset _ |>.mpr hx
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hx' (sub_self x)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree ?_
  change aeval (Matrix.toLinAlgEquiv' A) p = 0
  rw [aeval_algHom_apply, he, map_zero]

private theorem central_semisimple {H : MatrixLGroup W} (hH : H.IsReductiveModel)
    {z : ComplexGL H.n} (hz : z ∈ center H) :
    Module.End.IsSemisimple (Matrix.toLin' z.val) := by
  obtain ⟨w, hw, e⟩ := hH.2 z hz.1
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 w hw
  apply normal_semisimple
  constructor
  rw [Matrix.star_eq_conjTranspose, ← e]
  exact congrArg Units.val hc

private theorem pow_diff {K : Type*} [Group K] {H : Subgroup K} {s t : K}
    (h : s * t⁻¹ ∈ H) (hn : ∀ y ∈ H, t * y * t⁻¹ ∈ H) (n : ℕ) :
    s ^ n * (t ^ n)⁻¹ ∈ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : s ^ (n+1) * (t ^ (n+1))⁻¹ =
        (s * t⁻¹) * (t * (s ^ n * (t ^ n)⁻¹) * t⁻¹) := by
      rw [pow_succ', pow_succ' t, mul_inv_rev]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem h (hn _ ih)

private theorem conj_twist {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    L.twist * g * L.twist⁻¹ ∈ L.dual := by
  change (_, (1 : W)) ∈ L.group
  simpa using L.twist_conj (g, 1) hg

private theorem conj_s {s : ComplexGL L.n} (hs : s * L.twist⁻¹ ∈ L.dual)
    {y : ComplexGL L.n} (hy : y ∈ L.dual) : s * y * s⁻¹ ∈ L.dual := by
  have he : s * y * s⁻¹ =
      (s * L.twist⁻¹) * (L.twist * y * L.twist⁻¹) * (s * L.twist⁻¹)⁻¹ := by group
  rw [he]
  exact L.dual.mul_mem (L.dual.mul_mem hs (conj_twist hy)) (L.dual.inv_mem hs)

private theorem conj_center {s : ComplexGL L.n} (hs : s * L.twist⁻¹ ∈ L.dual)
    {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup) :
    s * z * s⁻¹ ∈ center L.toMatrixLGroup := by
  refine ⟨conj_s hs hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  have hy' : s⁻¹ * y * s ∈ L.dual := by
    let t := s * L.twist⁻¹
    have hm : t⁻¹ * y * t ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem (L.dual.inv_mem hs) hy) hs
    have he : s⁻¹ * y * s = L.twist⁻¹ * (t⁻¹ * y * t) * L.twist := by unfold t; group
    rw [he]
    change (_, (1 : W)) ∈ L.group
    simpa using L.twist_conj_inv (t⁻¹ * y * t, 1) hm
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
  have hh := congrArg (fun w => s * w * s⁻¹) hc
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh

theorem translate_semisimple (hL : L.toMatrixLGroup.IsReductiveModel)
    (ho : ∃ n : ℕ, 0 < n ∧ L.twist ^ n ∈ L.dual)
    {s z : ComplexGL L.n} (hs : s * L.twist⁻¹ ∈ L.dual)
    (hss : Module.End.IsSemisimple (Matrix.toLin' s.val))
    (hz : z ∈ center L.toMatrixLGroup) :
    Module.End.IsSemisimple (Matrix.toLin' (z * s).val) := by
  obtain ⟨n, hn, ht⟩ := ho
  have ha : s ^ n ∈ L.dual := by
    simpa using L.dual.mul_mem (pow_diff hs (fun _ h => conj_twist h) n) ht
  let b := (z * s) ^ n * (s ^ n)⁻¹
  have hb : b ∈ center L.toMatrixLGroup :=
    pow_diff (by simpa using hz : z * s * s⁻¹ ∈ center L.toMatrixLGroup)
      (fun _ h => conj_center hs h) n
  have hc : Commute b.val (s ^ n).val :=
    congrArg Units.val (Subgroup.mem_centralizer_iff.mp hb.2 _ ha).symm
  have he : (z * s) ^ n = b * s ^ n := by simp [b]
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (z * s).val)
  apply BaseChange.isSemisimple_of_isUnit_of_pow ((z * s).isUnit.map Matrix.toLinAlgEquiv') hn
  rw [← map_pow, ← Units.val_pow_eq_pow_val, he, Units.val_mul, map_mul]
  refine Module.End.IsSemisimple.mul_of_commute (hc.map Matrix.toLinAlgEquiv')
    (central_semisimple hL hb) ?_
  rw [Units.val_pow_eq_pow_val, map_pow]
  exact hss.pow n

section Product

variable (L) (s : ComplexGL L.n)

private def central : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ Subgroup.centralizer {s}

private def H : Subgroup (ComplexGL L.n) :=
  (Subgroup.connectedComponentOfOne (central L s)).map (central L s).subtype

private theorem H_set : (H L s : Set (ComplexGL L.n)) =
    connectedComponentIn {y | y ∈ L.dual ∧ s * y = y * s} 1 := by
  have he : {y | y ∈ L.dual ∧ s * y = y * s} = (central L s : Set (ComplexGL L.n)) := by
    ext y
    simp [central, Subgroup.mem_centralizer_iff]
  rw [he, connectedComponentIn_eq_image (central L s).one_mem]
  rfl

variable {L s}

private theorem H_sub {y : ComplexGL L.n} (hy : y ∈ H L s) :
    y ∈ L.dual ∧ s * y = y * s := by
  change y ∈ (H L s : Set _) at hy
  rw [H_set] at hy
  exact connectedComponentIn_subset {g | g ∈ L.dual ∧ s * g = g * s} 1 hy

private theorem H_closed (L : TwistedMatrixLGroup W) (s : ComplexGL L.n) :
    IsClosed {x : L.dual | x.val ∈ H L s} := by
  let S := {x : L.dual | x.val ∈ H L s}
  have him : Subtype.val '' S = (H L s : Set (ComplexGL L.n)) := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun h => ⟨⟨y, (H_sub h).1⟩, h, rfl⟩⟩
  have hp : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [H_set] at him
    exact him.symm ▸ (isPreconnected_connectedComponentIn (x := 1)
      (F := {g | g ∈ L.dual ∧ s * g = g * s}))
  have hc : closure S ⊆ {x : L.dual | s * x.val = x.val * s} :=
    closure_minimal (fun _ h => (H_sub h).2)
      (isClosed_eq (continuous_const.mul continuous_subtype_val)
        (continuous_subtype_val.mul continuous_const))
  apply isClosed_of_closure_subset
  intro x hx
  change x.val ∈ (H L s : Set _)
  rw [H_set]
  refine (hp.closure.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨1, subset_closure (show (1 : L.dual) ∈ S from (H L s).one_mem), rfl⟩ ?_ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, hc hy⟩

private theorem normalize_eq {K : Type*} [Group K] {s x a y : K}
    (hx : s * x * s⁻¹ = a * x) (hy : s * y = y * s)
    (ha : x * y * x⁻¹ * a = a * (x * y * x⁻¹)) :
    s * (x * y * x⁻¹) = x * y * x⁻¹ * s := by
  have hy' : MulAut.conj s y = y := by
    change s * y * s⁻¹ = y
    rw [hy, mul_inv_cancel_right]
  have hx' : MulAut.conj s x = a * x := hx
  rw [← mul_inv_eq_iff_eq_mul]
  change MulAut.conj s (x * y * x⁻¹) = _
  rw [map_mul, map_mul, map_inv, hx', hy', mul_inv_rev, mul_assoc a x y,
    ← mul_assoc, mul_assoc a (x * y), ← ha, mul_inv_cancel_right]

private theorem normalize {x : ComplexGL L.n × W} {a : ComplexGL L.n}
    (hx : x ∈ L.group) (ha : a ∈ center L.toMatrixLGroup)
    (he : s * x.1 * s⁻¹ = a * x.1) {y : ComplexGL L.n} (hy : y ∈ H L s) :
    x.1 * y * x.1⁻¹ ∈ H L s := by
  let f := fun g : ComplexGL L.n => x.1 * g * x.1⁻¹
  have hcont : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hp : IsPreconnected (H L s : Set (ComplexGL L.n)) := by
    rw [H_set]
    exact isPreconnected_connectedComponentIn
  change f y ∈ (H L s : Set _)
  rw [H_set]
  refine (hp.image f hcont.continuousOn).subset_connectedComponentIn
    ⟨1, (H L s).one_mem, by simp [f]⟩ ?_ ⟨y, hy, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨hg₁, hg₂⟩ := H_sub hg
  have ht : f g ∈ L.dual := by
    change (f g, (1 : W)) ∈ L.group
    have h := L.group.mul_mem (L.group.mul_mem hx
      (show (g, (1 : W)) ∈ L.group from hg₁)) (L.group.inv_mem hx)
    have eq : x * (g, (1 : W)) * x⁻¹ = (f g, (1 : W)) := by
      ext1
      · rfl
      · simp
    rwa [eq] at h
  exact ⟨ht, normalize_eq he hg₂ (Subgroup.mem_centralizer_iff.mp ha.2 _ ht)⟩

variable {C : Subgroup (ComplexGL L.n × W)} {a : W → ComplexGL L.n}
  (hc : C ≤ L.group) (ha : ∀ w, a w ∈ center L.toMatrixLGroup)
  (he : ∀ x ∈ C, s * x.1 * s⁻¹ = a x.2 * x.1)

private def productGroup (hc : C ≤ L.group) (ha : ∀ w, a w ∈ center L.toMatrixLGroup)
    (he : ∀ x ∈ C, s * x.1 * s⁻¹ = a x.2 * x.1) :
    Subgroup (ComplexGL L.n × W) where
  carrier := {x | ∃ g ∈ H L s, ∃ m ∈ C, x = (g, (1 : W)) * m}
  one_mem' := ⟨1, (H L s).one_mem, 1, C.one_mem, by rw [mul_one]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, m, hm, rfl⟩ ⟨k, hk, n, hn, rfl⟩
    refine ⟨g * (m.1 * k * m.1⁻¹), (H L s).mul_mem hg
      (normalize (hc hm) (ha _) (he _ hm) hk), m * n, C.mul_mem hm hn, ?_⟩
    ext1
    · simp only [Prod.fst_mul, mul_assoc, inv_mul_cancel_left]
    · simp
  inv_mem' := by
    rintro _ ⟨g, hg, m, hm, rfl⟩
    have hi := C.inv_mem hm
    refine ⟨_, normalize (hc hi) (ha _) (he _ hi) ((H L s).inv_mem hg),
      m⁻¹, hi, ?_⟩
    ext1
    · simp [mul_assoc]
    · simp

include hc ha he

private theorem product_set : (productGroup hc ha he : Set _) = dualProduct L s C := by
  unfold dualProduct
  rw [← H_set]
  rfl

private theorem product_le : productGroup hc ha he ≤ L.group := by
  rintro _ ⟨g, hg, m, hm, rfl⟩
  exact L.group.mul_mem (show (g, 1) ∈ L.group from (H_sub hg).1) (hc hm)

private theorem le_product : C ≤ productGroup hc ha he := by
  intro x hx
  exact ⟨1, (H L s).one_mem, x, hx, (one_mul x).symm⟩

private theorem fiber (hk : ∀ y : ComplexGL L.n, (y, (1 : W)) ∈ C → y ∈ H L s)
    (y : ComplexGL L.n) : (y, (1 : W)) ∈ productGroup hc ha he ↔ y ∈ H L s := by
  constructor
  · rintro ⟨g, hg, ⟨m, w⟩, hm, h⟩
    rw [Prod.mk_mul_mk, one_mul] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (H L s).mul_mem hg (hk _ hm)
  · intro hy
    exact ⟨y, hy, 1, C.one_mem, (mul_one _).symm⟩

private theorem product_closed [TopologicalSpace W]
    (hk : ∀ y : ComplexGL L.n, (y, (1 : W)) ∈ C → y ∈ H L s)
    (c : W →* ComplexGL L.n × W) (hcont : Continuous c)
    (hsec : ∀ w, c w ∈ C ∧ (c w).2 = w) :
    IsClosed {x : L.group | x.val ∈ productGroup hc ha he} := by
  let f (x : L.group) := x.val.1 * (c x.val.2).1⁻¹
  have eq (x : L.group) : (f x, (1 : W)) = x.val * (c x.val.2)⁻¹ := by
    ext1
    · rfl
    · simp [(hsec _).2]
  have hf (x : L.group) : f x ∈ L.dual := by
    change (f x, (1 : W)) ∈ L.group
    rw [eq]
    exact L.group.mul_mem x.property (L.group.inv_mem (hc (hsec _).1))
  let p (x : L.group) : L.dual := ⟨f x, hf x⟩
  have hp : Continuous p :=
    (continuous_subtype_val.fst.mul
      ((hcont.comp continuous_subtype_val.snd).fst.inv)).subtype_mk hf
  have heq : {x : L.group | x.val ∈ productGroup hc ha he} =
      p ⁻¹' {x : L.dual | x.val ∈ H L s} := by
    ext x
    change x.val ∈ productGroup hc ha he ↔ f x ∈ H L s
    rw [← fiber hc ha he hk, eq, (productGroup hc ha he).mul_mem_cancel_right
      ((productGroup hc ha he).inv_mem (le_product hc ha he (hsec _).1))]
  rw [heq]
  exact (H_closed L s).preimage hp

private theorem product_conj (x : ComplexGL L.n × W) (hx : x ∈ productGroup hc ha he) :
    (s, (1 : W)) * x * (s, (1 : W))⁻¹ = (a x.2, (1 : W)) * x := by
  obtain ⟨g, hg, m, hm, rfl⟩ := hx
  ext1
  · have e := (H_sub hg).2
    have e' := Subgroup.mem_centralizer_iff.mp (ha m.2).2 g (H_sub hg).1
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, one_mul]
    rw [← mul_assoc s, e, mul_assoc g s, mul_assoc, he _ hm, ← mul_assoc, e', mul_assoc]
  · simp

end Product

variable [TopologicalSpace W] {a : W → ComplexGL L.n}

theorem datumImage (D : EndoscopicDatum L a) :
    TwistedTransferFactor.IsDatumImage L a D.group (D.s * L.twist⁻¹) := by
  have act (x : ComplexGL L.n) :
      D.s * L.twist⁻¹ * TwistedTransferFactor.dualTwist L x * (D.s * L.twist⁻¹)⁻¹ =
        D.s * x * D.s⁻¹ := by
    unfold TwistedTransferFactor.dualTwist
    group
  refine ⟨D.le, D.split, D.s_mem, ?_, ⟨D.cocycle, D.isCocycle, D.cohomologous, ?_⟩, ?_⟩
  · rw [inv_mul_cancel_right]
    exact D.semisimple
  · intro x hx
    rw [act]
    exact congrArg Prod.fst (D.conj x hx)
  · simp only [act, mul_inv_eq_iff_eq_mul]
    exact D.dual_eq

private theorem adjust {K : Type*} [Group K] {s x a z v : K}
    (he : s * x * s⁻¹ = a * (z * (x * z⁻¹ * x⁻¹)) * x)
    (haz : z * a = a * z) (hav : v * a = a * v) (hvx : x * v = v * x) :
    v * z⁻¹ * s * x * (v * z⁻¹ * s)⁻¹ = a * x := by
  have haz' : z⁻¹ * a = a * z⁻¹ := (show Commute z a from haz).inv_left.eq
  calc
    _ = v * (z⁻¹ * (s * x * s⁻¹) * z) * v⁻¹ := by group
    _ = v * (a * x) * v⁻¹ := by
      rw [he, ← mul_assoc z⁻¹, ← mul_assoc z⁻¹, haz']
      group
    _ = a * x := by
      rw [← mul_assoc, hav, mul_assoc a v x, ← hvx, ← mul_assoc, mul_inv_cancel_right]

private theorem normalize_cocycle {M : DualSubgroup L}
    (ha : IsCocycle L.toMatrixLGroup a) (D : EndoscopicDatum M.model a) :
    ∃ z ∈ center M.model.toMatrixLGroup, ∀ v ∈ M.fixedCenter, ∀ x ∈ D.group,
      v * z * D.s * x.1 * (v * z * D.s)⁻¹ = a x.2 * x.1 := by
  obtain ⟨z, hz, he⟩ := D.cohomologous
  refine ⟨z⁻¹, (center M.model.toMatrixLGroup).inv_mem hz, ?_⟩
  intro v hv x hx
  have hc : D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 := congrArg Prod.fst (D.conj x hx)
  rw [he x (D.le hx)] at hc
  have comm := Subgroup.mem_centralizer_iff.mp (ha.2.1 x.2).2
  exact adjust hc (comm _ (M.le hz.1)) (comm _ (M.le hv.1.1))
    (Subgroup.mem_centralizer_iff.mp hv.2 _ ⟨x, D.le hx, rfl⟩)

private theorem smaller_centralizer {M : DualSubgroup L}
    (D : EndoscopicDatum M.model a) {z : ComplexGL L.n}
    (hz : z ∈ center M.model.toMatrixLGroup) :
    (D.dual : Set (ComplexGL L.n)) = connectedComponentIn
      {y | y ∈ M.model.dual ∧ z * D.s * y = y * (z * D.s)} 1 := by
  have he : {y | y ∈ M.model.dual ∧ z * D.s * y = y * (z * D.s)} =
      {y | y ∈ M.model.dual ∧ D.s * y = y * D.s} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    apply and_congr_right
    intro hy
    rw [← mul_assoc y, Subgroup.mem_centralizer_iff.mp hz.2 _ hy,
      mul_assoc, mul_assoc, mul_right_inj]
  rw [he]
  exact D.dual_eq

private theorem smaller_le {M : DualSubgroup L}
    (D : EndoscopicDatum M.model a) {z : ComplexGL L.n}
    (hz : z ∈ center M.model.toMatrixLGroup) :
    D.dual ≤ H L (z * D.s) := by
  change (D.dual : Set (ComplexGL L.n)) ⊆ (H L (z * D.s) : Set _)
  rw [smaller_centralizer D hz, H_set]
  exact connectedComponentIn_mono _ (fun _ h => ⟨M.le h.1, h.2⟩)

private theorem intersection {M : DualSubgroup L}
    (D : EndoscopicDatum M.model a) {z : ComplexGL L.n}
    (hz : z ∈ center M.model.toMatrixLGroup)
    (E : EndoscopicDatum L a) (he : E.s = z * D.s) (hle : D.dual ≤ E.dual) :
    (D.dual : Set (ComplexGL L.n)) = connectedComponentIn
      {y | y ∈ M.model.dual ∧ y ∈ E.dual} 1 := by
  apply Set.Subset.antisymm
  · have hp : IsPreconnected (D.dual : Set (ComplexGL L.n)) := by
      rw [smaller_centralizer D hz]
      exact isPreconnected_connectedComponentIn
    exact hp.subset_connectedComponentIn D.dual.one_mem (fun _ h => ⟨D.dual_le h, hle h⟩)
  · rw [smaller_centralizer D hz, ← he]
    exact connectedComponentIn_mono _ (fun _ h => ⟨h.1, E.commute_s_of_mem_dual h.2⟩)

end DualProduct

open DualProduct

theorem dualProductStatement : DualProductStatement.{u} := by
  intro W _ _ L M hM ho a ha D
  obtain ⟨z, hz, h⟩ := normalize_cocycle ha D
  refine ⟨z, hz, ?_⟩
  intro v hv
  let s := v * z * D.s
  have hz' := (center M.model.toMatrixLGroup).mul_mem hv.1 hz
  have hs : s * L.twist⁻¹ ∈ L.dual := by
    unfold s
    rw [mul_assoc]
    exact M.le (M.model.dual.mul_mem hz'.1 D.s_mem)
  have hss : Module.End.IsSemisimple (Matrix.toLin' s.val) :=
    translate_semisimple (L := M.model) hM ho D.s_mem D.semisimple hz'
  have hc : D.group ≤ L.group := D.le.trans M.le
  have he : ∀ x ∈ D.group, s * x.1 * s⁻¹ = a x.2 * x.1 := h v hv
  have hk : ∀ y : ComplexGL L.n, (y, (1 : W)) ∈ D.group → y ∈ H L s :=
    fun _ hy => smaller_le D hz' hy
  obtain ⟨c, hcont, hsec⟩ := D.split
  have hi := le_product hc ha.2.1 he
  let E : EndoscopicDatum L a :=
    { group := productGroup hc ha.2.1 he
      le := product_le hc ha.2.1 he
      isClosed := product_closed hc ha.2.1 he hk c hcont hsec
      s := s
      s_mem := hs
      semisimple := hss
      dual_eq := by
        rw [← H_set]
        exact Set.ext (fiber hc ha.2.1 he hk)
      split := ⟨c, hcont, fun w => ⟨hi (hsec w).1, (hsec w).2⟩⟩
      cocycle := a
      isCocycle := ha
      cohomologous := ⟨1, (center _).one_mem, by intros; simp⟩
      conj := product_conj hc ha.2.1 he }
  have hle : D.dual ≤ E.dual := fun _ hy => hi hy
  exact ⟨E, rfl, rfl, product_set hc ha.2.1 he, hi, hle,
    intersection D hz' E rfl hle, datumImage E⟩

end Langlands.Endoscopy.MW
