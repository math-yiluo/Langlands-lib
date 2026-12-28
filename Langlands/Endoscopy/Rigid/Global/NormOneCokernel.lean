import Langlands.Endoscopy.Rigid.Global.FiniteClassCriterion
import Langlands.Global.NormOneIdeleClassCompact
import Langlands.Global.PositiveRealIdeles

/-! # Norm-one representatives of the adelic cokernel

An invariant section of the idelic norm removes the norm of a representative.
The correction extends to the permutation lattice because the positive reals
are uniquely divisible. Extensions of norm-one maps have norm one as well.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NNReal

universe u v w

section General

variable {G : Type u} [Group G] {L : Type v} [AddCommGroup L]
  {D : Type w} [CommGroup D] {A : G →* Module.End ℤ L} {B : G → D →* D}

theorem equivMaps.nsmul (p : equivMaps A B) (n : ℕ) (x : L) :
    p.val (n • x) = p.val x ^ n := by
  induction n with
  | zero => rw [zero_smul, equivMaps.zero, pow_zero]
  | succ n hn => rw [succ_nsmul, equivMaps.add, hn, pow_succ]

/-- Positive real roots as a multiplicative homomorphism. -/
def rootHom (n : ℕ) : ℝ≥0ˣ →* ℝ≥0ˣ := Units.map (NNReal.rpowMonoidHom (n⁻¹ : ℝ))

theorem rootHom_pow {n : ℕ} (hn : n ≠ 0) (t : ℝ≥0ˣ) : rootHom n (t ^ n) = t := by
  apply Units.ext
  rw [show (rootHom n (t ^ n)).val = (t ^ n).val ^ (n⁻¹ : ℝ) from rfl,
    show (t ^ n).val = t.val ^ n from map_pow (Units.coeHom _) t n]
  exact NNReal.pow_rpow_inv_natCast _ hn

theorem pow_rootHom {n : ℕ} (hn : n ≠ 0) (t : ℝ≥0ˣ) : rootHom n t ^ n = t := by
  rw [← map_pow, rootHom_pow hn]

end General

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem invariant_section : ∃ s : ℝ≥0ˣ →* Ideles E,
    (∀ t, IdeleAbsoluteValue.full E (s t) = t) ∧ ∀ g : Γ, ∀ t, ideleAction E g (s t) = s t := by
  classical
  let n := Module.finrank ℚ E * Fintype.card Gal(E/F)
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos Module.finrank_pos Fintype.card_pos)
  let b := (PositiveRealIdeles.full E).toMonoidHom.comp (rootHom n)
  let s : ℝ≥0ˣ →* Ideles E := {
    toFun t := ∏ σ : Gal(E/F), ideleEquiv σ.toRingEquiv (b t)
    map_one' := by simp
    map_mul' := fun a c => by simp only [map_mul, Finset.prod_mul_distrib] }
  refine ⟨s, fun t => ?_, fun g t => ?_⟩
  · change IdeleAbsoluteValue.full E (∏ σ : Gal(E/F), ideleEquiv σ.toRingEquiv (b t)) = _
    simp only [map_prod, full_ideleEquiv_algEquiv, Finset.prod_const, Finset.card_univ]
    change IdeleAbsoluteValue.full E (PositiveRealIdeles.full E (rootHom n t)) ^ _ = _
    rw [PositiveRealIdeles.absoluteValue_full, ← pow_mul]
    exact pow_rootHom hn t
  · change ideleAction E g (∏ σ : Gal(E/F), ideleEquiv σ.toRingEquiv (b t)) =
      ∏ σ : Gal(E/F), ideleEquiv σ.toRingEquiv (b t)
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft (g.restrictNormal E))
    intro σ
    change _ = ideleEquiv (σ.toRingEquiv.trans (g.restrictNormal E).toRingEquiv) (b t)
    rw [ideleEquiv_trans]
    rfl

variable {E}

theorem full_ideleAction (g : Γ) (x : Ideles E) :
    IdeleAbsoluteValue.full E (ideleAction E g x) = IdeleAbsoluteValue.full E x :=
  full_ideleEquiv_algEquiv (g.restrictNormal E) x

/-- Multiply by the order of the finite character module to land in the relations. -/
def timesCard (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) : Y ι i →ₗ[ℤ] X ι i :=
  (Nat.card (M ι i) • LinearMap.id : Y ι i →ₗ[ℤ] Y ι i).codRestrict (X ι i) (by
    intro y
    rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul,
      card_nsmul_eq_zero'])

theorem timesCard_apply (x : X ι i) : timesCard ι i x.val = Nat.card (M ι i) • x :=
  Subtype.ext rfl

theorem timesCard_act (g : Γ) (y : Y ι i) :
    timesCard ι i (actY ι i g y) = actX ι i g (timesCard ι i y) := by
  apply Subtype.ext
  change Nat.card (M ι i) • actY ι i g y = actY ι i g (Nat.card (M ι i) • y)
  rw [map_nsmul]

/-- The idelic norm of a relation map extends to an invariant multiplicative
function on the permutation lattice. -/
theorem exists_norm_extension (p : relationIdeles ι i E) :
    ∃ f : Y ι i → ℝ≥0ˣ, f 0 = 1 ∧ (∀ y z, f (y + z) = f y * f z) ∧
      (∀ (g : Γ) y, f (actY ι i g y) = f y) ∧
      ∀ x : X ι i, f x.val = IdeleAbsoluteValue.full E (p.val x) := by
  let n := Nat.card (M ι i)
  let f (y : Y ι i) := rootHom n (IdeleAbsoluteValue.full E (p.val (timesCard ι i y)))
  refine ⟨f, ?_, fun y z => ?_, fun g y => ?_, fun x => ?_⟩
  · unfold f
    rw [map_zero, equivMaps.zero, map_one, map_one]
  · unfold f
    rw [map_add, equivMaps.add, map_mul, map_mul]
  · unfold f
    rw [timesCard_act, equivMaps.act, full_ideleAction]
  · unfold f
    rw [timesCard_apply, equivMaps.nsmul, map_pow]
    exact rootHom_pow (Nat.ne_of_gt Nat.card_pos) _

theorem exists_normOne_ideleC (hE : E.fixingSubgroup ≤ i.level.subgroup) (c : Coker ι i) :
    ∃ p : relationIdeles ι i E, (∀ x, IdeleAbsoluteValue.full E (p.val x) = 1) ∧
      ideleC ι i E p = c := by
  obtain ⟨p, rfl⟩ := ideleC_surjective ι hE c
  obtain ⟨f, h0, ha, hg, hx⟩ := exists_norm_extension p
  obtain ⟨s, hs, he⟩ := invariant_section E
  let q : relationIdeles ι i E := ⟨fun x => s (f x.val), by
    change s (f 0) = 1
    rw [h0, map_one], by
    intro x y
    change s (f (x.val + y.val)) = _
    rw [ha, map_mul], by
    intro g x
    change s (f (actY ι i g x.val)) = ideleAction E g (s (f x.val))
    rw [hg, he]⟩
  have hq : ideleC ι i E q = 1 := by
    apply (ideleC_eq_one_iff hE q).mpr
    refine ⟨⟨fun y => ideleClassMap E (s (f y)), ?_, ?_, ?_⟩, fun _ => rfl⟩
    · simp only [h0, map_one]
    · intro y z
      simp only [ha, map_mul]
    · intro g y
      simp only [hg]
      exact congrArg (ideleClassMap E) (he g (f y)).symm
  refine ⟨p / q, fun x => ?_, by rw [map_div, hq, div_one]⟩
  change IdeleAbsoluteValue.full E (p.val x / s (f x.val)) = 1
  rw [map_div, hs, hx, div_self']

/-- An extension of a norm-one map has norm one on the whole permutation lattice. -/
theorem normOne_of_extension (p : relationIdeles ι i E)
    (hp : ∀ x, IdeleAbsoluteValue.full E (p.val x) = 1) (f : permClasses ι i E)
    (hf : ∀ x : X ι i, f.val x.val = ideleClassMap E (p.val x)) (y : Y ι i) :
    IdeleAbsoluteValue.ideleClass E (f.val y) = 1 := by
  have hn : Nat.card (M ι i) ≠ 0 := Nat.ne_of_gt Nat.card_pos
  rw [← rootHom_pow hn (IdeleAbsoluteValue.ideleClass E (f.val y)), ← map_pow,
    ← equivMaps.nsmul]
  change rootHom _ (IdeleAbsoluteValue.ideleClass E (f.val (timesCard ι i y).val)) = 1
  rw [hf]
  change rootHom _ (IdeleAbsoluteValue.full E (p.val (timesCard ι i y))) = 1
  rw [hp, map_one]

end Langlands.Endoscopy.Rigid.Global.LevelFirst
