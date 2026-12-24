import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof

/-! # Tame generation of the transport action: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open IsLocalRing
open Langlands.LocalField Langlands.LocalGalois Langlands.LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace TransportGeneration

section Roots

variable {L : Type*} [Field L] {p : ℕ}

theorem component_mul (ζ ζ' : TameRoots L p) (e : TameIndex p) :
    (ζ * ζ').component e = ζ.component e * ζ'.component e := rfl

theorem component_one (e : TameIndex p) : (1 : TameRoots L p).component e = 1 := rfl

theorem component_pow (ζ : TameRoots L p) (n : ℕ) (e : TameIndex p) :
    (ζ ^ n).component e = ζ.component e ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, component_mul, ih, pow_succ]

theorem component_inv (ζ : TameRoots L p) (e : TameIndex p) :
    (ζ⁻¹).component e = (ζ.component e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← component_mul, inv_mul_cancel, component_one]

theorem component_ne_zero (ζ : TameRoots L p) (e : TameIndex p) : ζ.component e ≠ 0 :=
  Units.ne_zero _

/-- An `M`-th root of a compatible family whose `M`-th component is trivial. -/
theorem exists_pow_eq (hp : p.Prime) (ζ : TameRoots L p) (M : TameIndex p)
    (h : ζ.component M = 1) : ∃ w : TameRoots L p, w ^ M.val = ζ := by
  let eM : TameIndex p → TameIndex p := fun e => ⟨e.val * M.val, Nat.mul_pos e.2.1 M.2.1,
    fun hd => (hp.dvd_mul.mp hd).elim e.2.2 M.2.2⟩
  refine ⟨mkTameRoots (fun e => ζ.component (eM e)) (fun e => ?_) (fun e e' he => ?_),
    tameRoots_ext fun e => ?_⟩
  · have h' := tameRoots_component_pow_div ζ (e := M) (m := eM e) (dvd_mul_left _ _)
    rw [show (eM e).val / M.val = e.val from Nat.mul_div_cancel _ M.2.1, h] at h'
    exact h'
  · have h' := tameRoots_component_pow_div ζ (e := eM e) (m := eM e')
      (Nat.mul_dvd_mul_right he _)
    rwa [show (eM e').val / (eM e).val = e'.val / e.val from
      Nat.mul_div_mul_right _ _ M.2.1] at h'
  · rw [component_pow, mkTameRoots_component]
    have h' := tameRoots_component_pow_div ζ (e := e) (m := eM e) (dvd_mul_right _ _)
    rwa [show (eM e).val / e.val = M.val from Nat.mul_div_cancel_left _ e.2.1] at h'

end Roots

section Multiplier

variable {k : Type r} [Field k] [Finite k]

omit [Finite k] in
theorem onGrade_eq (τ : TameOperator k) (r : ℚ) (y : AlgebraicClosure k) :
    τ.onGrade r y = τ.multiplier r * τ.gamma y := rfl

omit [Finite k] in
/-- The multiplier at a depth whose denominator divides a tame index `e`, through the
component at `e`. -/
theorem multiplier_eq_of_dvd (τ : TameOperator k) (r : ℚ) (e : TameIndex (ringChar k))
    (h : r.den ∣ e.val) :
    τ.multiplier r = τ.zeta.component e ^ (r.num * ((e.val / r.den : ℕ) : ℤ)) := by
  have hr : ¬ ringChar k ∣ r.den := fun hp => e.prop.2 (hp.trans h)
  rw [TameOperator.multiplier, dite_eq_left hr,
    ← tameRoots_component_pow_div τ.zeta (e := tameDen r hr) (m := e) h, mul_comm, zpow_mul,
    zpow_natCast]
  rfl

theorem num_mul_div_den (q : ℚ) {m : ℕ} (hm : q.den ∣ m) :
    ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * m := by
  obtain ⟨c, rfl⟩ := hm
  rw [Nat.mul_div_cancel_left c q.den_pos, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    ← mul_assoc, Rat.mul_den_eq_num]

/-- The multiplier is additive at tame depths. -/
theorem multiplier_add (τ : TameOperator k) {r s : ℚ} (hr : ¬ ringChar k ∣ r.den)
    (hs : ¬ ringChar k ∣ s.den) :
    τ.multiplier (r + s) = τ.multiplier r * τ.multiplier s := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let e : TameIndex (ringChar k) := ⟨r.den * s.den, Nat.mul_pos r.den_pos s.den_pos,
    fun h => (hp.dvd_mul.mp h).elim hr hs⟩
  have hrs : (r + s).den ∣ e.val := Rat.add_den_dvd r s
  rw [multiplier_eq_of_dvd τ r e (dvd_mul_right _ _), multiplier_eq_of_dvd τ s e (dvd_mul_left _ _),
    multiplier_eq_of_dvd τ (r + s) e hrs, ← zpow_add₀ (component_ne_zero _ _)]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, num_mul_div_den _ hrs, num_mul_div_den _ (dvd_mul_right _ _),
    num_mul_div_den _ (dvd_mul_left _ _), add_mul]

theorem tame_add {r s : ℚ} (hr : ¬ ringChar k ∣ r.den) (hs : ¬ ringChar k ∣ s.den) :
    ¬ ringChar k ∣ (r + s).den := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  intro h
  exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd r s))).elim hr hs

omit [Finite k] in
/-- The multiplier of a composite operator. -/
theorem multiplier_comp {τ₁ τ₂ τ₃ : TameOperator k}
    (hζ : ∀ e, τ₃.zeta.component e = τ₁.gamma (τ₂.zeta.component e) * τ₁.zeta.component e)
    (r : ℚ) : τ₃.multiplier r = τ₁.gamma (τ₂.multiplier r) * τ₁.multiplier r := by
  unfold TameOperator.multiplier
  split_ifs with hr
  · rw [map_one, one_mul]
  · rw [hζ, mul_zpow, map_zpow₀]

/-- Integral multiples of a depth. -/
theorem den_dvd_of_mul_eq {s : ℚ} {m : ℕ} {n : ℤ} (h : s * m = n) :
    s.den ∣ m ∧ n = s.num * ((m / s.den : ℕ) : ℤ) := by
  have h1 : (s.num : ℚ) * m = n * s.den := by
    rw [← h, mul_right_comm, Rat.mul_den_eq_num]
  have h2 : s.num * (m : ℤ) = n * s.den := by exact_mod_cast h1
  have hd : (s.den : ℤ) ∣ s.num * m := ⟨n, by rw [h2, mul_comm]⟩
  have hd' : (s.den : ℤ) ∣ m :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_comm]; exact s.reduced)
  have hdm : s.den ∣ m := by exact_mod_cast hd'
  refine ⟨hdm, ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [num_mul_div_den _ hdm, h]

omit [Finite k] in
theorem multiplier_of_mul_eq (τ : TameOperator k) (M : TameIndex (ringChar k)) {s : ℚ} {n : ℤ}
    (hs : s * M.val = n) : τ.multiplier s = τ.zeta.component M ^ n := by
  obtain ⟨hd, rfl⟩ := den_dvd_of_mul_eq hs
  exact multiplier_eq_of_dvd τ s M hd

/-- The arithmetic Frobenius raises to the power `q`. -/
theorem arithmeticFrobenius_apply (z : AlgebraicClosure k) :
    arithmeticFrobenius k z = z ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

end Multiplier

section Galois

variable {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "K" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

theorem realizedBy_iff (B : TameFrame A) (τ : TameOperator k) (g : Gal(K/F)) :
    τ.RealizedBy B g ↔ B.residueAut g = τ.gamma ∧
      ∀ e, B.residue (IsLocalRing.residue O (B.galRootRatio g e)) = τ.zeta.component e := by
  constructor
  · rintro ⟨σ, hσ, hg⟩
    exact (B.realizes_iff τ σ g (fun x => (hg x).symm)).mp hσ
  · intro h
    have := B.normal_tameField
    exact ⟨g.restrictNormal B.tameField,
      (B.realizes_iff τ _ g (fun x => AlgEquiv.restrictNormal_commutes g B.tameField x)).mpr h,
      fun x => (AlgEquiv.restrictNormal_commutes g B.tameField x).symm⟩

theorem realizedBy_congr {τ : TameOperator k} {g g' : Gal(K/F)}
    (h : ∀ x : B.tameField, g x.val = g' x.val) : τ.RealizedBy B g ↔ τ.RealizedBy B g' :=
  ⟨fun ⟨σ, hσ, hg⟩ => ⟨σ, hσ, fun x => (h x).symm.trans (hg x)⟩,
    fun ⟨σ, hσ, hg⟩ => ⟨σ, hσ, fun x => (h x).trans (hg x)⟩⟩

/-- The product of two realizers realizes the composite operator. -/
theorem realizedBy_mul {τ₁ τ₂ τ₃ : TameOperator k} {g₁ g₂ : Gal(K/F)}
    (h₁ : τ₁.RealizedBy B g₁) (h₂ : τ₂.RealizedBy B g₂)
    (hγ : τ₃.gamma = τ₁.gamma * τ₂.gamma)
    (hζ : ∀ e, τ₃.zeta.component e = τ₁.gamma (τ₂.zeta.component e) * τ₁.zeta.component e) :
    τ₃.RealizedBy B (g₁ * g₂) := by
  rw [realizedBy_iff] at h₁ h₂ ⊢
  refine ⟨by rw [map_mul, h₁.1, h₂.1, hγ], fun e => ?_⟩
  have hroot : (g₁ * g₂) (B.root e) =
      (((unramifiedIntegerMap g₁ (B.galRootRatio g₂ e) * B.galRootRatio g₁ e : O) : U) : K) *
        B.root e := by
    rw [AlgEquiv.mul_apply, B.apply_root_eq_mul g₂ e, map_mul, B.apply_root_eq_mul g₁ e,
      ← coe_unramifiedIntegerMap, ← mul_assoc]
    rfl
  rw [B.galRootRatio_eq_of_apply_root (g₁ * g₂) e hroot, map_mul, map_mul, hζ, ← h₂.2 e,
    ← h₁.2 e, ← h₁.1]
  congr 1
  exact (B.residueAut_apply g₁ (coe_unramifiedIntegerMap g₁ _)).symm

theorem realizedBy_one : (⟨1, 1⟩ : TameOperator k).RealizedBy B 1 := by
  rw [realizedBy_iff]
  refine ⟨map_one _, fun e => ?_⟩
  have h : B.galRootRatio 1 e = 1 :=
    B.galRootRatio_eq_of_apply_root 1 e (by simp)
  rw [h, map_one, map_one]
  rfl

theorem realizedBy_pow {w : TameRoots (AlgebraicClosure k) (ringChar k)} {g : Gal(K/F)}
    (h : (⟨1, w⟩ : TameOperator k).RealizedBy B g) (n : ℕ) :
    (⟨1, w ^ n⟩ : TameOperator k).RealizedBy B (g ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact realizedBy_one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    refine realizedBy_mul h ih (mul_one (1 : Gal(AlgebraicClosure k/k))).symm fun e => ?_
    show (w * w ^ n).component e =
      (1 : Gal(AlgebraicClosure k/k)) ((w ^ n).component e) * w.component e
    rw [component_mul, AlgEquiv.one_apply, mul_comm]

end Galois

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] rootsFinite

/-- Distinct root vectors are linearly independent: a nonzero multiple of one root
vector determines the root and the scalar. -/
theorem root_smul_eq (C : Chart R P) {x y : K} {b b' : R} (hx : x ≠ 0)
    (h : x • C.root b = y • C.root b') : b = b' ∧ x = y := by
  classical
  have hs : ∀ (c : R) (z : K), z • C.root c = C.expand (0, Pi.single c z) := by
    intro c z
    rw [C.expand_zero_left, Finset.sum_eq_single c]
    · rw [Pi.single_eq_same]
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha, zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rw [hs, hs] at h
  have hb : (Pi.single b x : R → K) b = (Pi.single b' y : R → K) b :=
    congrFun (congrArg Prod.snd (C.expand.injective h)) b
  rw [Pi.single_eq_same] at hb
  by_cases hbb : b = b'
  · subst hbb
    rw [Pi.single_eq_same] at hb
    exact ⟨rfl, hb⟩
  · rw [Pi.single_eq_of_ne hbb] at hb
    exact absurd hb hx

variable {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ}

/-- The root data of a product of realizers. -/
theorem data_mul (ht : C.Realizes t) (hv : t.Position v) {τ₁ τ₂ τ₃ : TameOperator k}
    {g₁ g₂ : Gal(K/F)} (h₁ : τ₁.RealizedBy B g₁) (h₂ : τ₂.RealizedBy B g₂)
    (h₃ : τ₃.RealizedBy B (g₁ * g₂)) (a : R) :
    t.index τ₃ a = t.index τ₁ (t.index τ₂ a) ∧
      (t.residue τ₃ a : AlgebraicClosure k) =
        τ₁.onGrade (t.shift τ₂ a) (t.residue τ₂ a) * t.residue τ₁ (t.index τ₂ a) := by
  obtain ⟨c₃, hc₃r, hc₃⟩ := ht.multiplier τ₃ (g₁ * g₂) h₃ a
  obtain ⟨c₂, hc₂r, hc₂⟩ := ht.multiplier τ₂ g₂ h₂ a
  obtain ⟨c₁, hc₁r, hc₁⟩ := ht.multiplier τ₁ g₁ h₁ (t.index τ₂ a)
  obtain ⟨σ₁, hσ₁, hg₁⟩ := h₁
  have hne : (c₃.val.val : K) ≠ 0 := by
    intro h0
    have hc0 : c₃ = 0 := Subtype.ext (Subtype.ext h0)
    rw [hc0, map_zero] at hc₃r
    exact (t.residue τ₃ a).ne_zero hc₃r.symm
  have hprod : (g₁ * g₂) • C.root a =
      (g₁ c₂.val.val * c₁.val.val) • C.root (t.index τ₁ (t.index τ₂ a)) := by
    rw [mul_smul, hc₂, coefficient_smul_smul, hc₁, smul_smul]
  rw [hc₃] at hprod
  obtain ⟨hi, hc⟩ := root_smul_eq C hne hprod
  refine ⟨hi, ?_⟩
  have hl₂ : HasLead P (t.shift τ₂ a) c₂.val (t.residue τ₂ a) := ⟨c₂.property, hc₂r⟩
  have hl₁ : HasLead P (t.shift τ₁ (t.index τ₂ a)) c₁.val (t.residue τ₁ (t.index τ₂ a)) :=
    ⟨c₁.property, hc₁r⟩
  have hd : t.shift τ₂ a + t.shift τ₁ (t.index τ₂ a) = t.shift τ₃ a := by
    have e₁ := hv τ₁ (t.index τ₂ a)
    have e₂ := hv τ₂ a
    have e₃ := hv τ₃ a
    rw [hi] at e₃
    linarith
  have hl := ((hl₂.map hσ₁).mul hl₁).congr_depth hd
  have hx : σ₁ c₂.val * c₁.val = c₃.val := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hg₁, hc]
  rw [hx] at hl
  rw [← hc₃r]
  exact hl.reduce_eq c₃.property

/-- Elements fixing the weights and the root vectors realize operators with trivial data. -/
theorem trivial_of_fix (ht : C.Realizes t) (hv : t.Position v) {n : Gal(K/F)}
    {τ : TameOperator k} (hτ : τ.RealizedBy B n) (hw : WeightImage.weightHom ht n = 1)
    (hr : ∀ a, n • C.root a = C.root a) :
    t.weight τ = 1 ∧ ∀ a, t.index τ a = a ∧ (t.residue τ a : AlgebraicClosure k) = 1 := by
  refine ⟨by rw [← WeightImage.weightHom_eq ht hτ, hw], fun a => ?_⟩
  obtain ⟨c, hcr, hc⟩ := ht.multiplier τ n hτ a
  rw [hr a, ← one_smul K (C.root a)] at hc
  obtain ⟨hi, h1⟩ := root_smul_eq C one_ne_zero hc
  refine ⟨hi.symm, ?_⟩
  have hs : t.shift τ a = 0 := by
    have e := hv τ a
    rw [← hi] at e
    linarith
  have hc1 : c.val = 1 := Subtype.ext h1.symm
  have hl₀ : HasLead P (t.shift τ a) c.val (t.residue τ a) := ⟨c.property, hcr⟩
  rw [hc1, hs] at hl₀
  have hl₁ := (hl₀.mul hl₀).congr_depth (add_zero (0 : ℚ))
  rw [one_mul] at hl₁
  have e₁ := hl₀.reduce_eq hl₀.fst
  have e₂ := hl₁.reduce_eq hl₀.fst
  rw [e₁] at e₂
  exact mul_left_cancel₀ (Units.ne_zero _) (e₂.symm.trans (mul_one _).symm)

/-- The semilinear action of an arbitrary tame operator on the coordinates at `v`. -/
def sAct (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k)
    (z : Residues R k) : Residues R k :=
  ((τ.gamma.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1).comp
      (t.weight τ).symm.toLinearMap,
    fun b => (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.multiplier (-v (D.datum.root ((t.index τ).symm b))) *
        τ.gamma (z.2 ((t.index τ).symm b)))

omit [Finite k] in
theorem sAct_inertia (t : Transport R k) (v : ToralPoint D ℚ)
    (ζ : TameRoots (AlgebraicClosure k) (ringChar k)) :
    sAct t v ⟨1, ζ⟩ = t.act v ⟨1, ζ⟩ := by
  funext z
  refine Prod.ext (LinearMap.ext fun χ => rfl) (funext fun b => rfl)

theorem sAct_frobenius (t : Transport R k) (v : ToralPoint D ℚ) :
    sAct t v (frobeniusOperator k) = t.frobenius (frobeniusOperator k) := by
  funext z
  refine Prod.ext rfl (funext fun b => ?_)
  change _ * _ * _ = _ * _
  rw [TameOperator.multiplier_eq_one_of_zeta _ rfl, mul_one]

/-- The composition law of the semilinear actions. -/
theorem sAct_mul (ht : C.Realizes t) (hv : t.Position v)
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) {τ₁ τ₂ τ₃ : TameOperator k}
    (hγ : τ₃.gamma = τ₁.gamma * τ₂.gamma)
    (hζ : ∀ e, τ₃.zeta.component e = τ₁.gamma (τ₂.zeta.component e) * τ₁.zeta.component e) :
    t.weight τ₃ = t.weight τ₁ * t.weight τ₂ ∧
      ∀ z, sAct t v τ₃ z = sAct t v τ₁ (sAct t v τ₂ z) := by
  obtain ⟨g₁, h₁⟩ := WeightImage.exists_realizer B τ₁
  obtain ⟨g₂, h₂⟩ := WeightImage.exists_realizer B τ₂
  have h₃ := realizedBy_mul h₁ h₂ hγ hζ
  have hw := WeightImage.weight_mul ht h₁ h₂ h₃
  have hd := data_mul ht hv h₁ h₂ h₃
  refine ⟨hw, fun z => Prod.ext ?_ (funext fun b => ?_)⟩
  · apply LinearMap.ext
    intro χ
    show τ₃.gamma (z.1 ((t.weight τ₃).symm χ)) =
      τ₁.gamma (τ₂.gamma (z.1 ((t.weight τ₂).symm ((t.weight τ₁).symm χ))))
    rw [hγ, hw]
    rfl
  · obtain ⟨a, rfl⟩ := (t.index τ₃).surjective b
    show (t.residue τ₃ ((t.index τ₃).symm (t.index τ₃ a)) : AlgebraicClosure k) *
        τ₃.multiplier (-v (D.datum.root ((t.index τ₃).symm (t.index τ₃ a)))) *
          τ₃.gamma (z.2 ((t.index τ₃).symm (t.index τ₃ a))) =
      (t.residue τ₁ ((t.index τ₁).symm (t.index τ₃ a)) : AlgebraicClosure k) *
        τ₁.multiplier (-v (D.datum.root ((t.index τ₁).symm (t.index τ₃ a)))) *
          τ₁.gamma ((t.residue τ₂ ((t.index τ₂).symm ((t.index τ₁).symm (t.index τ₃ a))) :
              AlgebraicClosure k) *
            τ₂.multiplier (-v (D.datum.root ((t.index τ₂).symm ((t.index τ₁).symm
              (t.index τ₃ a))))) *
            τ₂.gamma (z.2 ((t.index τ₂).symm ((t.index τ₁).symm (t.index τ₃ a)))))
    rw [Equiv.symm_apply_apply, (hd a).1, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      (hd a).2, multiplier_comp hζ, hγ, AlgEquiv.mul_apply, map_mul, map_mul, onGrade_eq]
    have hsh : t.shift τ₂ a = v (D.datum.root a) + -v (D.datum.root (t.index τ₂ a)) := by
      have := hv τ₂ a
      linarith
    have htsh : ¬ ringChar k ∣ (t.shift τ₂ a).den := by
      rw [hsh]
      exact tame_add (htame a) (by rw [Rat.neg_den]; exact htame _)
    have hneg : ¬ ringChar k ∣ (-v (D.datum.root a)).den := by
      rw [Rat.neg_den]; exact htame a
    have key : τ₁.multiplier (-v (D.datum.root (t.index τ₂ a))) =
        τ₁.multiplier (t.shift τ₂ a) * τ₁.multiplier (-v (D.datum.root a)) := by
      rw [← multiplier_add τ₁ htsh hneg]
      congr 1
      rw [hsh]
      ring
    rw [key]
    ring

/-- The finite level: one tame index through whose component the linear action of
every inertia operator factors. -/
theorem finite_level (ht : C.Realizes t) (hv : t.Position v)
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) :
    ∃ M : TameIndex (ringChar k), (∀ a : R, (v (D.datum.root a)).den ∣ M.val) ∧
      ∀ ζ : TameRoots (AlgebraicClosure k) (ringChar k), ζ.component M = 1 →
        t.act v ⟨1, ζ⟩ = id ∧ t.weight ⟨1, ζ⟩ = 1 := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨Eg, hEg, hg⟩ := LeviCoverIndexProof.exists_finite_fixing C.G
    (fun _ : PUnit.{u + 1} => C.g)
  obtain ⟨L, hL, hLfix⟩ :=
    GroupScheme.torusLatticeGaloisContinuity F (SeparableClosure F) C.p.torus C.p.isSplitTorus
  have hker : (Eg ⊔ L).fixingSubgroup ≤ (WeightImage.weightHom ht).ker := by
    intro σ hσ
    rw [IntermediateField.fixingSubgroup_sup] at hσ
    obtain ⟨hσg, hσL⟩ := Subgroup.mem_inf.mp hσ
    have hσL' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (L.fixingSubgroup.inv_mem hσL)
    rw [MonoidHom.mem_ker, WeightImage.weightHom_eq ht (WeightImage.exists_realizedBy B σ).choose_spec]
    exact WeightImage.weight_eq_one ht (WeightImage.exists_realizedBy B σ).choose_spec
      (hg σ hσg PUnit.unit) (hLfix σ⁻¹ hσL').1
  have hkerOpen : IsOpen ((WeightImage.weightHom ht).ker : Set Gal(K/F)) :=
    Subgroup.isOpen_mono hker (IntermediateField.fixingSubgroup_isOpen _)
  let S : Subgroup Gal(K/F) := (WeightImage.weightHom ht).ker ⊓
    ⨅ a : R, MulAction.stabilizer Gal(K/F) (C.root a)
  have hSo : IsOpen (S : Set Gal(K/F)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hkerOpen.inter (isOpen_iInter_of_finite fun a => isOpen_stabilizer C.G (C.root a))
  have hfixT : ∀ g ∈ B.tameField.fixingSubgroup, ∀ x : B.tameField, g x.val = x.val :=
    fun g hg x => (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg _ x.property
  have hTS : B.tameField.fixingSubgroup ≤ S := by
    intro g hg
    refine Subgroup.mem_inf.mpr ⟨?_, Subgroup.mem_iInf.mpr fun a => ?_⟩
    · obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B g
      have hτ1 : τ.RealizedBy B 1 := (realizedBy_congr (fun x => (hfixT g hg x).trans rfl)).mp hτ
      rw [MonoidHom.mem_ker, WeightImage.weightHom_eq ht hτ, ← WeightImage.weightHom_eq ht hτ1,
        map_one]
    · exact ht.tame g (hfixT g hg) a
  have := fixingSubgroup_tameField_normal B
  have hTN : B.tameField.fixingSubgroup ≤ S.normalCore := Subgroup.normal_le_normalCore.mpr hTS
  have hNo : IsOpen (S.normalCore : Set Gal(K/F)) := isOpen_normalCore S hSo
  have : Finite (Gal(K/F) ⧸ S.normalCore) := Subgroup.quotient_finite_of_isOpen _ hNo
  have : S.normalCore.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : S.normalCore.Normal := Subgroup.normalCore_normal S
  have hJ := B.not_dvd_card_inertia_map S.normalCore hTN
  have hJpos : 0 < Nat.card ((separableInertia F).map (QuotientGroup.mk' S.normalCore)) :=
    Nat.card_pos
  let M : TameIndex (ringChar k) :=
    ⟨Nat.card ((separableInertia F).map (QuotientGroup.mk' S.normalCore)) *
        ∏ a : R, (v (D.datum.root a)).den,
      Nat.mul_pos hJpos (Finset.prod_pos fun a _ => Rat.den_pos _), fun hd =>
        (hp.dvd_mul.mp hd).elim hJ fun h => by
          obtain ⟨a, -, ha⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
          exact htame a ha⟩
  refine ⟨M, fun a => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) _,
    fun ζ hζ => ?_⟩
  obtain ⟨w, hw⟩ := exists_pow_eq hp ζ M hζ
  obtain ⟨g, hgw⟩ := WeightImage.exists_realizer B (⟨1, w⟩ : TameOperator k)
  have hgI : g ∈ separableInertia F :=
    (B.residueAut_eq_one_iff g).mp ((realizedBy_iff B _ g).mp hgw).1
  have hgN : g ^ M.val ∈ S.normalCore := by
    have hmem : QuotientGroup.mk' S.normalCore g ∈
        (separableInertia F).map (QuotientGroup.mk' S.normalCore) :=
      Subgroup.mem_map_of_mem _ hgI
    have h1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hmem⟩ :
      (separableInertia F).map (QuotientGroup.mk' S.normalCore))))
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one] at h1
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    change (QuotientGroup.mk' S.normalCore g) ^
      (Nat.card ((separableInertia F).map (QuotientGroup.mk' S.normalCore)) *
        ∏ a : R, (v (D.datum.root a)).den) = 1
    rw [pow_mul, h1, one_pow]
  have hreal := realizedBy_pow hgw M.val
  rw [hw] at hreal
  have hgS := Subgroup.mem_inf.mp (Subgroup.normalCore_le S hgN)
  obtain ⟨hw1, hia⟩ := trivial_of_fix ht hv hreal hgS.1
    (fun a => MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hgS.2 a))
  refine ⟨funext fun z => Prod.ext (LinearMap.ext fun χ => ?_) (funext fun b => ?_), hw1⟩
  · show z.1 ((t.weight ⟨1, ζ⟩).symm χ) = z.1 χ
    rw [hw1]
    rfl
  · have hsymm : (t.index ⟨1, ζ⟩).symm b = b := (Equiv.symm_apply_eq _).mpr (hia b).1.symm
    show (t.residue ⟨1, ζ⟩ ((t.index ⟨1, ζ⟩).symm b) : AlgebraicClosure k) *
        (⟨1, ζ⟩ : TameOperator k).multiplier (-v (D.datum.root ((t.index ⟨1, ζ⟩).symm b))) *
          z.2 ((t.index ⟨1, ζ⟩).symm b) = z.2 b
    rw [hsymm, (hia b).2, multiplier_eq_of_dvd _ _ M (by
      rw [Rat.neg_den]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)) _)]
    show 1 * ζ.component M ^ _ * z.2 b = z.2 b
    rw [hζ, one_zpow, one_mul, one_mul]

end Chart

section Generator

/-- The product of the positive integers up to `j` that are prime to `p`. -/
def tameFactorial (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => tameFactorial p j * (if p ∣ j + 1 then 1 else j + 1)

theorem tameFactorial_pos (p j : ℕ) : 0 < tameFactorial p j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih =>
    show 0 < tameFactorial p j * (if p ∣ j + 1 then 1 else j + 1)
    split_ifs
    · simpa using ih
    · exact Nat.mul_pos ih (Nat.succ_pos j)

theorem not_dvd_tameFactorial {p : ℕ} (hp : p.Prime) (j : ℕ) : ¬ p ∣ tameFactorial p j := by
  induction j with
  | zero => exact hp.not_dvd_one
  | succ j ih =>
    show ¬ p ∣ tameFactorial p j * (if p ∣ j + 1 then 1 else j + 1)
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact ih h
    · split_ifs at h with hj
      · exact hp.not_dvd_one h
      · exact hj h

theorem tameFactorial_dvd_succ (p j : ℕ) : tameFactorial p j ∣ tameFactorial p (j + 1) :=
  dvd_mul_right _ _

theorem tameFactorial_dvd_of_le (p : ℕ) {j j' : ℕ} (h : j ≤ j') :
    tameFactorial p j ∣ tameFactorial p j' := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact ih.trans (tameFactorial_dvd_succ p _)

theorem dvd_tameFactorial (p : ℕ) {e : ℕ} (he : 0 < e) (hpe : ¬ p ∣ e) :
    e ∣ tameFactorial p e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  show j + 1 ∣ tameFactorial p j * (if p ∣ j + 1 then 1 else j + 1)
  simp only [hpe, ↓reduceIte]
  exact dvd_mul_left _ _

theorem div_eq_div_mul_div {a b c : ℕ} (hc : 0 < c) (hb : 0 < b) (h₁ : b ∣ a) (h₂ : c ∣ b) :
    a / c = a / b * (b / c) := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  rw [Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ hc, mul_assoc,
    Nat.mul_div_cancel_left _ hc, mul_comm]

variable {k : Type r} [Field k] [Finite k]

omit [Finite k] in
/-- A primitive root of unity of order `n` is a power of a primitive root of any order
`n'` divisible by `n` and prime to the characteristic. -/
theorem exists_primitive_lift {n n' : ℕ} (hd : n ∣ n') (hpos : 0 < n')
    (hn' : ¬ ringChar k ∣ n') {g : AlgebraicClosure k} (hg : IsPrimitiveRoot g n) :
    ∃ h : AlgebraicClosure k, IsPrimitiveRoot h n' ∧ h ^ (n' / n) = g := by
  have : NeZero (n' : k) := ⟨fun h => hn' ((ringChar.spec k n').mp h)⟩
  have : NeZero n' := ⟨hpos.ne'⟩
  obtain ⟨ρ, hρ⟩ := HasEnoughRootsOfUnity.prim (M := AlgebraicClosure k) (n := n')
  have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hd hpos
  have : NeZero n := ⟨hnpos.ne'⟩
  have hcpos : 0 < n' / n := Nat.div_pos (Nat.le_of_dvd hpos hd) hnpos
  have hρc : IsPrimitiveRoot (ρ ^ (n' / n)) n := by
    have h' := hρ.pow_of_dvd hcpos.ne' (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd hpos.ne'] at h'
  obtain ⟨i, -, rfl⟩ := hρc.eq_pow_of_pow_eq_one hg.pow_eq_one
  have hcop : i.Coprime n := (hρc.pow_iff_coprime hnpos i).mp hg
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (n := n) (m := n') hd (ZMod.unitOfCoprime i hcop)
  refine ⟨ρ ^ (u : ZMod n').val, hρ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  apply pow_eq_pow_of_modEq_of_pow_eq_one hρc.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ← ZMod.unitsMap_val hd, hu,
    ZMod.coe_unitOfCoprime]

variable (k) in
/-- A compatible sequence of primitive roots of unity of orders `tameFactorial p j`. -/
def primSeq : (j : ℕ) → {g : AlgebraicClosure k // IsPrimitiveRoot g (tameFactorial (ringChar k) j)}
  | 0 => ⟨1, IsPrimitiveRoot.one⟩
  | j + 1 =>
    ⟨(exists_primitive_lift (k := k) (tameFactorial_dvd_succ _ j) (tameFactorial_pos _ (j + 1))
        (not_dvd_tameFactorial (CharP.char_is_prime k (ringChar k)) (j + 1))
        (primSeq j).2).choose,
      (exists_primitive_lift (k := k) (tameFactorial_dvd_succ _ j) (tameFactorial_pos _ (j + 1))
        (not_dvd_tameFactorial (CharP.char_is_prime k (ringChar k)) (j + 1))
        (primSeq j).2).choose_spec.1⟩

theorem primSeq_succ_pow (j : ℕ) :
    (primSeq k (j + 1)).1 ^ (tameFactorial (ringChar k) (j + 1) / tameFactorial (ringChar k) j) =
      (primSeq k j).1 :=
  (exists_primitive_lift (k := k) (tameFactorial_dvd_succ _ j) (tameFactorial_pos _ (j + 1))
    (not_dvd_tameFactorial (CharP.char_is_prime k (ringChar k)) (j + 1))
    (primSeq k j).2).choose_spec.2

theorem primSeq_pow_of_le {j j' : ℕ} (h : j ≤ j') :
    (primSeq k j').1 ^ (tameFactorial (ringChar k) j' / tameFactorial (ringChar k) j) =
      (primSeq k j).1 := by
  induction h with
  | refl => rw [Nat.div_self (tameFactorial_pos _ _), pow_one]
  | step h ih =>
    rw [div_eq_div_mul_div (tameFactorial_pos _ _) (tameFactorial_pos _ _)
      (tameFactorial_dvd_succ _ _) (tameFactorial_dvd_of_le _ h), pow_mul, primSeq_succ_pow, ih]

/-- A compatible family of roots of unity all of whose components are primitive. -/
theorem exists_generator :
    ∃ ξ : TameRoots (AlgebraicClosure k) (ringChar k), ∀ e, IsPrimitiveRoot (ξ.component e) e.val := by
  have hprim : ∀ e : TameIndex (ringChar k), IsPrimitiveRoot
      ((primSeq k e.val).1 ^ (tameFactorial (ringChar k) e.val / e.val)) e.val := by
    intro e
    have hd := dvd_tameFactorial (ringChar k) e.2.1 e.2.2
    have h' := (primSeq k e.val).2.pow_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (tameFactorial_pos _ _) hd) e.2.1).ne' (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd (tameFactorial_pos _ _).ne'] at h'
  refine ⟨mkTameRoots (fun e => (primSeq k e.val).1 ^ (tameFactorial (ringChar k) e.val / e.val))
    (fun e => (hprim e).pow_eq_one) (fun e m hem => ?_), fun e => hprim e⟩
  have hle : e.val ≤ m.val := Nat.le_of_dvd m.2.1 hem
  rw [← pow_mul, ← primSeq_pow_of_le (k := k) hle, ← pow_mul]
  congr 1
  rw [← div_eq_div_mul_div e.2.1 m.2.1 (dvd_tameFactorial _ m.2.1 m.2.2) hem,
    ← div_eq_div_mul_div e.2.1 (tameFactorial_pos _ _) (tameFactorial_dvd_of_le _ hle)
      (dvd_tameFactorial _ e.2.1 e.2.2)]

end Generator

end TransportGeneration

open TransportGeneration in
theorem transportGeneration : TransportGenerationStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t v ht hv htame
  obtain ⟨M, -, hM⟩ := finite_level ht hv htame
  obtain ⟨ξ, hξ⟩ := exists_generator (k := k)
  have hmul : ∀ ζ₁ ζ₂ : TameRoots (AlgebraicClosure k) (ringChar k),
      t.weight ⟨1, ζ₁ * ζ₂⟩ = t.weight ⟨1, ζ₁⟩ * t.weight ⟨1, ζ₂⟩ ∧
        t.act v ⟨1, ζ₁ * ζ₂⟩ = t.act v ⟨1, ζ₁⟩ ∘ t.act v ⟨1, ζ₂⟩ := by
    intro ζ₁ ζ₂
    obtain ⟨hw, hs⟩ := sAct_mul ht hv htame (τ₁ := ⟨1, ζ₁⟩) (τ₂ := ⟨1, ζ₂⟩)
      (τ₃ := ⟨1, ζ₁ * ζ₂⟩) (mul_one (1 : Gal(AlgebraicClosure k/k))).symm fun e => by
        show (ζ₁ * ζ₂).component e =
          (1 : Gal(AlgebraicClosure k/k)) (ζ₂.component e) * ζ₁.component e
        rw [component_mul, AlgEquiv.one_apply, mul_comm]
    refine ⟨hw, funext fun z => ?_⟩
    have h := hs z
    rwa [sAct_inertia, sAct_inertia, sAct_inertia] at h
  have hpow : ∀ (ζ : TameRoots (AlgebraicClosure k) (ringChar k)) (n : ℕ),
      t.weight ⟨1, ζ ^ n⟩ = t.weight ⟨1, ζ⟩ ^ n ∧
        t.act v ⟨1, ζ ^ n⟩ = (t.act v ⟨1, ζ⟩)^[n] := by
    intro ζ n
    induction n with
    | zero =>
      rw [pow_zero ζ, pow_zero (t.weight ⟨1, ζ⟩), Function.iterate_zero]
      exact ⟨(hM 1 (component_one M)).2, (hM 1 (component_one M)).1⟩
    | succ n ih =>
      rw [pow_succ' ζ n, pow_succ' (t.weight ⟨1, ζ⟩) n, (hmul ζ (ζ ^ n)).1, (hmul ζ (ζ ^ n)).2,
        ih.1, ih.2, Function.iterate_succ']
      exact ⟨rfl, rfl⟩
  have hξm : (ξ ^ M.val).component M = 1 := by
    rw [component_pow]
    exact (hξ M).pow_eq_one
  have hFr : ∀ z : AlgebraicClosure k, (frobeniusOperator k).gamma z = z ^ Nat.card k :=
    arithmeticFrobenius_apply
  obtain ⟨hw₁, hs₁⟩ := sAct_mul ht hv htame (τ₁ := frobeniusOperator k) (τ₂ := ⟨1, ξ⟩)
    (τ₃ := ⟨(frobeniusOperator k).gamma, ξ ^ Nat.card k⟩) (mul_one _).symm fun e => by
      show (ξ ^ Nat.card k).component e =
        (frobeniusOperator k).gamma (ξ.component e) *
          (1 : TameRoots (AlgebraicClosure k) (ringChar k)).component e
      rw [component_pow, hFr, component_one, mul_one]
  obtain ⟨hw₂, hs₂⟩ := sAct_mul ht hv htame (τ₁ := ⟨1, ξ ^ Nat.card k⟩)
    (τ₂ := frobeniusOperator k) (τ₃ := ⟨(frobeniusOperator k).gamma, ξ ^ Nat.card k⟩)
    (one_mul _).symm fun e => by
      show (ξ ^ Nat.card k).component e =
        (1 : Gal(AlgebraicClosure k/k))
          ((1 : TameRoots (AlgebraicClosure k) (ringChar k)).component e) *
          (ξ ^ Nat.card k).component e
      rw [component_one, map_one, one_mul]
  refine ⟨⟨1, ξ⟩, ⟨1, ξ ^ M.val⟩, M.val, ξ.component M, M.2.1,
    fun h => M.2.2 ((ringChar.spec k M.val).mp h), hξ M, rfl, rfl,
    fun s n hs => multiplier_of_mul_eq _ M hs, ?_, ?_, ?_, (hM _ hξm).1, ?_, ?_, ?_⟩
  · rw [← (hpow ξ M.val).2]
    exact (hM _ hξm).1
  · rw [← (hpow ξ M.val).1]
    exact (hM _ hξm).2
  · rintro ⟨gam, ζ'⟩ hγ
    change gam = 1 at hγ
    subst hγ
    have : NeZero M.val := ⟨M.2.1.ne'⟩
    obtain ⟨c, -, hc⟩ := (hξ M).eq_pow_of_pow_eq_one (tameRoots_component_pow ζ' M)
    have hε : (ζ' * (ξ ^ c)⁻¹).component M = 1 := by
      rw [component_mul, component_inv, component_pow, hc,
        mul_inv_cancel₀ (component_ne_zero _ _)]
    refine ⟨c, ?_, fun s n hs => ?_⟩
    · have hζ' : ζ' = ξ ^ c * (ζ' * (ξ ^ c)⁻¹) := by
        rw [mul_comm ζ', mul_inv_cancel_left]
      rw [hζ', (hmul _ _).2, (hpow ξ c).2, (hM _ hε).1, Function.comp_id]
    · rw [multiplier_of_mul_eq _ M hs, multiplier_of_mul_eq _ M hs]
      show ζ'.component M ^ n = (ξ.component M ^ n) ^ c
      rw [← hc, ← zpow_natCast (ξ.component M) c, ← zpow_mul,
        ← zpow_natCast (ξ.component M ^ n) c, ← zpow_mul, mul_comm]
  · intro s hs h1
    have h2 : ξ.component (tameDen s hs) ^ ((M.val : ℤ) * s.num) = 1 := by
      rw [TameOperator.multiplier, dite_eq_left hs] at h1
      change (ξ ^ M.val).component (tameDen s hs) ^ s.num = 1 at h1
      rwa [component_pow, ← zpow_natCast, ← zpow_mul] at h1
    rw [(hξ (tameDen s hs)).zpow_eq_one_iff_dvd] at h2
    have hd : ((tameDen s hs).val : ℤ) ∣ M.val :=
      Int.dvd_of_dvd_mul_left_of_gcd_one h2 (by rw [Int.gcd_comm]; exact s.reduced)
    obtain ⟨c, hc⟩ := hd
    refine ⟨s.num * c, ?_⟩
    have hc' : ((M.val : ℕ) : ℚ) = (s.den : ℚ) * c := by exact_mod_cast hc
    rw [hc', ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul]
  · intro z
    have e₁ := hs₁ z
    have e₂ := hs₂ z
    rw [sAct_inertia, sAct_frobenius] at e₁
    rw [sAct_inertia, sAct_frobenius, (hpow ξ (Nat.card k)).2] at e₂
    rw [← e₁, e₂]
  · intro χ
    have h := hw₁.symm.trans hw₂
    rw [(hpow ξ (Nat.card k)).1] at h
    exact congrArg (fun f => f χ) h

end Langlands.Endoscopy.Weighted.Facet
