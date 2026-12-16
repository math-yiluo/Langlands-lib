import Langlands.Ngo.Counting.TwistedPoint
import Langlands.CategoryTheory.GroupoidPresentationProof
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.CharZero.Defs

/-! # Component averaging for a Frobenius-twisted action groupoid -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t w

variable {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
  {σ : P ≃* P} {τ : M ≃ M} {B : Type t} [CommGroup B] {σB : B ≃* B}
  {c : P →* B} {s : B → P}

/-- For a given source twist, the labels reaching a selected twist form one
copy of the fixed kernel in each component of the label group. -/
private theorem selectedLabels (hc : ∀ h, c (σ h) = σB (c h)) (hs : Function.RightInverse s c)
    (hLang : ∀ k, c k = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = k) (p : P) :
    ∃ f : B × FixedKernel c σ → P, Function.Injective f ∧
      ∀ h, (∃ b, h * p * (σ h)⁻¹ = s b) ↔ ∃ j, f j = h := by
  let L : P →* P := MonoidHom.id P / σ.toMonoidHom
  have twist (h : P) : h * p * (σ h)⁻¹ = L h * p := by
    change _ = h / σ h * p
    rw [div_eq_mul_inv, mul_right_comm]
  let d (a : B) := a * c p * (σB a)⁻¹
  have component (h : P) : c (L h * p) = d (c h) := by
    rw [← twist, map_mul, map_mul, map_inv, hc]
  have lift (a : B) : ∃ g, c g = a ∧ L g * p = s (d a) := by
    obtain ⟨u, hu, hL⟩ := hLang (s (d a) / (L (s a) * p)) (by
      rw [map_div, component, hs _, hs _, div_self'])
    refine ⟨u * s a, by rw [map_mul, hu, one_mul, hs _], ?_⟩
    have hLu : L u = s (d a) / (L (s a) * p) := by
      change u / σ u = _
      rw [div_eq_mul_inv u, hL]
    rw [map_mul, mul_assoc, hLu, div_mul_cancel]
  choose g cg hg using lift
  let f (j : B × FixedKernel c σ) := j.2.val * g j.1
  have cf (j : B × FixedKernel c σ) : c (f j) = j.1 := by
    unfold f
    rw [map_mul, j.2.property.1, one_mul, cg]
  refine ⟨f, ?_, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨a, u⟩ ⟨b, v⟩ heq
    have hab : a = b := (cf (a, u)).symm.trans ((congrArg c heq).trans (cf (b, v)))
    subst b
    have huv : u = v := Subtype.ext (mul_right_cancel (b := g a) heq)
    rw [huv]
  · rintro ⟨b, hb⟩
    rw [twist] at hb
    have hd : d (c h) = b := by rw [← component, hb, hs _]
    have heq : L h = L (g (c h)) := mul_right_cancel (hb.trans (by rw [hg, hd]))
    have hfix : L (h / g (c h)) = 1 := by rw [map_div, heq, div_self']
    change (h / g (c h)) / σ (h / g (c h)) = 1 at hfix
    refine ⟨(c h, ⟨h / g (c h), by rw [map_div, cg, div_self'], (div_eq_one.mp hfix).symm⟩), ?_⟩
    exact div_mul_cancel _ _
  · rintro ⟨⟨a, u⟩, rfl⟩
    have hu : L u.val = 1 := div_eq_one.mpr u.property.2.symm
    refine ⟨d a, ?_⟩
    rw [twist]
    change L (u.val * g a) * p = _
    rw [map_mul, hu, one_mul, hg]

/-- The indexed family consists of all points fixed by the selected twists. -/
private def selectedPoint (he : ∀ h m, τ (h • m) = σ h • τ m) (s : B → P)
    (i : Σ b, FixedTwist (s b) τ) : TwistedGroupoid σ τ he :=
  ActionCategory.objEquiv P _ ⟨i.2.val, s i.1, i.2.property⟩

/-- A label determines the target index as well as the arrow into the family. -/
private theorem selectedArrows {he : ∀ h m, τ (h • m) = σ h • τ m}
    (hc : ∀ h, c (σ h) = σB (c h)) (hs : Function.RightInverse s c)
    (hLang : ∀ k, c k = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = k)
    (x : TwistedGroupoid σ τ he) :
    Nonempty ((B × FixedKernel c σ) ≃ ArrowsTo (selectedPoint he s) x) := by
  let label (z : ArrowsTo (selectedPoint he s) x) : P := z.2.hom
  have hinj : Function.Injective label := by
    rintro ⟨⟨a, m⟩, f⟩ ⟨⟨b, n⟩, g⟩ (h : (f.hom : P) = g.hom)
    have htarget : (selectedPoint he s ⟨a, m⟩).back = (selectedPoint he s ⟨b, n⟩).back := by
      have hf : (f.hom : P) • x.back = (selectedPoint he s ⟨a, m⟩).back := f.map_val
      have hg : (g.hom : P) • x.back = (selectedPoint he s ⟨b, n⟩).back := g.map_val
      exact hf.symm.trans ((congrArg (· • x.back) h).trans hg)
    have hab : a = b := hs.injective (congrArg TwistedPoint.twist htarget)
    subst b
    have hmn : m = n := Subtype.ext (congrArg TwistedPoint.point htarget)
    subst n
    have hfg : f = g := Functor.Elements.hom_ext h
    subst g
    rfl
  obtain ⟨f, hf, range⟩ := selectedLabels hc hs hLang x.back.twist
  have lift (j : B × FixedKernel c σ) : ∃ z, label z = f j := by
    obtain ⟨b, hb⟩ := (range (f j)).mpr ⟨j, rfl⟩
    let y := f j • x.back
    have ht : y.twist = s b := hb
    let m : FixedTwist (s b) τ := ⟨y.point, by rw [← ht]; exact y.fixed⟩
    have hy : y = (selectedPoint he s ⟨b, m⟩).back := TwistedPoint.ext rfl ht
    exact ⟨⟨⟨b, m⟩, Functor.Elements.homMk (f j) hy⟩, rfl⟩
  choose F hF using lift
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro i j hij
    exact hf ((hF i).symm.trans ((congrArg label hij).trans (hF j)))
  · intro z
    have hz : label z • x.back = (selectedPoint he s z.1).back := z.2.map_val
    obtain ⟨j, hj⟩ := (range (label z)).mp ⟨z.1.1, congrArg TwistedPoint.twist hz⟩
    exact ⟨j, hinj ((hF j).trans hj)⟩

/-- The mass for an invariant component character, normalized by the rational
kernel order, is the mean of the character-weighted twisted fixed point counts. -/
theorem componentAverage : ComponentAverageStatement.{u, v, t, w} := by
  classical
  intro P _ M _ σ τ he B _ _ σB c hc s hs hLang hker hfin
  let unit : FixedKernel c σ := ⟨1, map_one c, map_one σ⟩
  have : Nonempty (FixedKernel c σ) := ⟨unit⟩
  let (b : B) : Fintype (FixedTwist (s b) τ) := Fintype.ofFinite _
  let r := selectedPoint he s
  let e (x : TwistedGroupoid σ τ he) := Classical.choice (selectedArrows hc hs hLang x)
  have covers (x : TwistedGroupoid σ τ he) : ∃ i, Nonempty (x ≅ r i) := by
    obtain ⟨i, f⟩ := e x (1, unit)
    exact ⟨i, ⟨asIso f⟩⟩
  have arrows (i) : Finite (ArrowsTo r (r i)) := Finite.of_equiv _ (e (r i))
  obtain ⟨H, hsum⟩ :=
    presentation.{u, max u v, max t v, w, 0}.1 _ _ r covers arrows
  refine ⟨H, ?_⟩
  intro K _ _ κ hκ
  have hne : (Nat.card (FixedKernel c σ) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have count (i) : Nat.card (ArrowsTo r (r i)) = Nat.card B * Nat.card (FixedKernel c σ) := by
    exact (Nat.card_congr (e (r i)).symm).trans (Nat.card_prod _ _)
  rw [hsum, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro b _
  simp only [count, Nat.cast_mul]
  change (Nat.card (FixedKernel c σ) : K) *
    (∑ _ : FixedTwist (s b) τ, (κ (c (s b)) : K) /
      ((Nat.card B : K) * (Nat.card (FixedKernel c σ) : K))) = _
  rw [hs b, ← Finset.sum_div, ← mul_div_assoc,
    mul_comm (Nat.card B : K), mul_div_mul_left _ _ hne,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

end Langlands.Ngo.Counting
