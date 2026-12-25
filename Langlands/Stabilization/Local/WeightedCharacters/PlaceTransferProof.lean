import Langlands.Stabilization.Local.WeightedCharacters.PlaceTransfer

/-! # Multiplicities in the splitting of endoscopic weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Coefficient MeasureTheory Classical Finset

universe k i w y

namespace PlaceTransfer

private theorem compositeKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) (hf : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  let p : (g.comp f).ker →* g.ker :=
    (f.comp (g.comp f).ker.subtype).codRestrict g.ker (fun x => x.property)
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  let e : p.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
      invFun := fun x => ⟨⟨x.val, by
        change g (f x.val) = 1
        rw [MonoidHom.mem_ker.mp x.property, map_one]⟩,
        Subtype.ext (MonoidHom.mem_ker.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Subgroup.card_ker_mul_card_of_surjective hp, Nat.card_congr e]

private theorem productKernel {U : Type*} [Fintype U] {B : U → Type*} [∀ v, Group (B v)]
    {C : U → Type*} [∀ v, Group (C v)] (g : ∀ v, B v →* C v) :
    Nat.card (MonoidHom.piMap g).ker = ∏ v, Nat.card (g v).ker := by
  let e : (MonoidHom.piMap g).ker ≃ (∀ v, (g v).ker) :=
    { toFun := fun x v => ⟨x.val v, congrFun (MonoidHom.mem_ker.mp x.property) v⟩
      invFun := fun x => ⟨fun v => (x v).val, funext fun v => (x v).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_pi

variable {W : Type k} [Group W] [TopologicalSpace W]
  {ι : Type i} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]

private theorem kernel_ne (P : CentreTranslates W) (s : ↥P.S) : Nat.card (P.r s).ker ≠ 0 := by
  have h := (P.G s).finiteOrder
  rw [P.order] at h
  exact left_ne_zero_of_mul h

private theorem weight (P : CentreTranslates W) (s : ↥P.S) :
    (P.G s).weight P.M = (Nat.card (P.r s).ker : ℂ)⁻¹ := by
  have hm : (barredCentreOrder P.M.D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.M.finiteOrder
  simp only [Elliptic.weight, iLevi, ite_eq_left (P.G s).elliptic, P.order, Nat.cast_mul,
    Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, mul_inv, mul_assoc, inv_mul_cancel₀ hm, mul_one]

variable {P : CentreTranslates W} {L : ∀ v, CentreTranslates (V v)} (X : PlaceTransfer P L)

private theorem kernel_id (s : ↥P.S) :
    Nat.card X.q.ker * (∏ v, Nat.card ((L v).r (X.project s v)).ker) =
      Nat.card (P.r s).ker * Nat.card (X.q' s).ker := by
  let g := fun v => (L v).r (X.project s v)
  have eq : (MonoidHom.piMap g).comp X.q = (X.q' s).comp (P.r s) :=
    MonoidHom.ext fun z => funext (X.square s z)
  rw [← productKernel, ← compositeKernel X.q _ X.onto, eq]
  exact compositeKernel (P.r s) (X.q' s) (P.surj s)

private theorem kernel_weight (s : ↥P.S) :
    Function.Surjective (X.q' s) ∧ Finite (X.q' s).ker ∧
      (P.G s).weight P.M * X.e 1 s = (Nat.card X.q.ker : ℂ)⁻¹ *
        ∏ v, ((L v).G (X.project s v)).weight (L v).M := by
  have h := X.kernel_id s
  refine ⟨?_, ?_, ?_⟩
  · intro t
    choose a ha using fun v => (L v).surj (X.project s v) (t v)
    obtain ⟨b, hb⟩ := X.onto a
    exact ⟨P.r s b, funext fun v => (X.square s b v).symm.trans (by rw [hb]; exact ha v)⟩
  · have := X.finite
    apply Nat.finite_of_card_ne_zero
    apply right_ne_zero_of_mul (a := Nat.card (P.r s).ker)
    rw [← h]
    exact mul_ne_zero Nat.card_pos.ne' (prod_ne_zero_iff.mpr fun v _ => kernel_ne _ _)
  · simp only [weight, e, Complex.ofReal_one, one_div, prod_inv_distrib,
      ← Nat.cast_prod, ← mul_inv, ← Nat.cast_mul, h]

private theorem fibre (t : ∀ v, ↥(L v).S) :
    (univ.filter fun s => X.project s = t).card = Nat.card X.q.ker := by
  obtain ⟨b, hb⟩ := X.onto (fun v => (t v).val)
  let F := univ.filter fun s => X.project s = t
  have hx (s : ↥F) : X.q s.val.val = X.q b := by
    rw [hb]
    exact funext fun v => congrArg Subtype.val (congrFun (mem_filter.mp s.property).2 v)
  have hy (x : X.q.ker) : X.q (x.val * b) = fun v => (t v).val := by
    rw [map_mul, MonoidHom.mem_ker.mp x.property, one_mul, hb]
  let lift (x : X.q.ker) : ↥P.S :=
    ⟨x.val * b, (X.support _).mpr fun v => by rw [hy x]; exact (t v).property⟩
  let equiv : ↥F ≃ X.q.ker :=
    { toFun := fun s => ⟨s.val.val * b⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx s, mul_inv_cancel]⟩
      invFun := fun x => ⟨lift x, mem_filter.mpr ⟨mem_univ _,
        funext fun v => Subtype.ext (congrFun (hy x) v)⟩⟩
      left_inv := fun s => Subtype.ext (Subtype.ext (inv_mul_cancel_right _ _))
      right_inv := fun x => Subtype.ext (mul_inv_cancel_right _ _) }
  rw [← Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem factor (d : ℝ) (f : ∀ v, ↥(L v).S → ℂ) :
    P.sum (fun s => X.e d s * X.product f s) = (d : ℂ) * ∏ v, (L v).sum (f v) := by
  have := X.finite
  have hq : (Nat.card X.q.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let F := fun (t : ∀ v, ↥(L v).S) =>
    (d : ℂ) * ∏ v, ((L v).G (t v)).weight (L v).M * f v (t v)
  have h (s : ↥P.S) : (P.G s).weight P.M * (X.e d s * X.product f s) =
      (Nat.card X.q.ker : ℂ)⁻¹ * F (X.project s) := by
    have he : X.e d s = X.e 1 s * d := by simp [e, div_eq_mul_inv, mul_comm]
    dsimp only [F, product]
    rw [he, ← mul_assoc, ← mul_assoc, (X.kernel_weight s).2.2, prod_mul_distrib]
    ring
  unfold CentreTranslates.sum
  rw [Fintype.prod_sum, mul_sum, ← sum_fiberwise univ X.project]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ _s ∈ univ.filter (fun s => X.project s = t),
          (Nat.card X.q.ker : ℂ)⁻¹ * F t := by
      refine sum_congr rfl fun s hs => ?_
      rw [h s, (mem_filter.mp hs).2]
    _ = F t := by rw [sum_const, X.fibre, nsmul_eq_mul, mul_inv_cancel_left₀ hq]

end PlaceTransfer

theorem placeTransfer : PlaceTransferStatement.{k,i,w,y} := by
  intro W _ _ ι _ V _ _ P L X
  refine ⟨X.kernel_weight, X.fibre, X.factor, ?_⟩
  intro d Y _ μ f hf
  have hi (a : ℝ) (s : ↥P.S) (_ : s ∈ univ) :
      Integrable (fun y => (P.G s).weight P.M * (X.e a s * X.product (f y) s)) μ :=
    ((hf s).const_mul _).const_mul _
  constructor
  · have he : (fun y => ∏ v, (L v).sum (f y v)) =
        fun y => P.sum (fun s => X.e 1 s * X.product (f y) s) := by
      funext y
      rw [X.factor, Complex.ofReal_one, one_mul]
    rw [he]
    exact integrable_finsetSum univ (hi 1)
  · rw [← integral_const_mul]
    simp_rw [← X.factor d]
    unfold CentreTranslates.sum
    rw [integral_finsetSum univ (hi d)]
    simp_rw [integral_const_mul]

end Langlands.Stabilization.Local.WeightedCharacters
