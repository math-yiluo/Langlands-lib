import Langlands.Stabilization.Ordinary.Local.PrimitiveTranslate
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.FieldTheory.Finite.Basic

open Langlands.Global Filter IntermediateField
open NumberField (RingOfIntegers)
open scoped NumberField

namespace Langlands.Stabilization.Ordinary.Local

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem generatesLine (c d : K) (h : ℚ⟮c⟯ = ⊤ ∨ ℚ⟮d⟯ = ⊤) :
    ∀ᶠ t : ℤ in cofinite, ℚ⟮c + t * d⟯ = ⊤ := by
  have := Field.finite_intermediateField_of_exists_primitive_element ℚ K
    (Field.exists_primitive_element ℚ K)
  have hA (A : IntermediateField ℚ K) : ∀ᶠ t : ℤ in cofinite, c + t * d ∈ A → A = ⊤ := by
    apply eventually_cofinite.mpr
    apply Set.Subsingleton.finite
    intro i hi j hj
    by_contra hne
    refine hi fun hc => ?_
    have hd : c + j * d ∈ A := Classical.byContradiction fun hn => hj fun h => (hn h).elim
    have e : (i : K) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hdiff : ((i : K) - j) * d ∈ A := by
      rw [sub_mul]
      simpa only [add_sub_add_left_eq_sub] using A.sub_mem hc hd
    have hdm : d ∈ A := by
      simpa only [mul_div_cancel_left₀ _ e] using
        A.div_mem hdiff (A.sub_mem (A.intCast_mem i) (A.intCast_mem j))
    have hcm : c ∈ A := by
      simpa using A.sub_mem hc (A.mul_mem (A.intCast_mem i) hdm)
    apply top_unique
    rcases h with h|h
    · rw [← h]
      exact adjoin_simple_le_iff.mpr hcm
    · rw [← h]
      exact adjoin_simple_le_iff.mpr hdm
  filter_upwards [eventually_all.mpr hA] with t ht
  exact ht _ (mem_adjoin_simple_self ℚ _)

private theorem primitiveScale {x : K} (hx : ℚ⟮x⟯ = ⊤) (n : ℤ) (hn : n ≠ 0) :
    ℚ⟮n • x⟯ = ⊤ := by
  rw [zsmul_eq_mul]
  apply top_unique
  rw [← hx]
  apply adjoin_simple_le_iff.mpr
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  simpa only [mul_div_cancel_left₀ _ hn'] using
    (ℚ⟮(n : K) * x⟯).div_mem (mem_adjoin_simple_self ℚ _) (intCast_mem _ n)

private theorem representatives (a : Kˣ) :
    ∃ x y : 𝓞 K, y ≠ 0 ∧ (x : K) = (a : K) * (y : K) ∧
      ℚ⟮(x : K)⟯ = ⊤ ∧ ℚ⟮(y : K)⟯ = ⊤ := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : K, b ≠ 0 ∧ ℚ⟮b⟯ = ⊤ := by
    obtain ⟨b,hb⟩ := Field.exists_primitive_element ℚ K
    by_cases h : b = 0
    · exact ⟨1, one_ne_zero, top_unique (by rw [← hb, h]; exact adjoin_simple_le_iff.mpr (zero_mem _))⟩
    exact ⟨b,h,hb⟩
  have ha : (a : K) ≠ 0 := a.ne_zero
  have hy : ∀ᶠ t : ℤ in cofinite, b + t * (b / (a : K)) ≠ 0 := by
    apply eventually_cofinite.mpr
    apply Set.Subsingleton.finite
    intro i hi j hj
    have h := (not_not.mp hi).trans (not_not.mp hj).symm
    exact_mod_cast mul_right_cancel₀ (div_ne_zero hb.1 ha) (add_left_cancel h)
  obtain ⟨t, ht, hx, hy⟩ := (hy.and ((generatesLine ((a : K) * b) b (Or.inr hb.2)).and
    (generatesLine b (b / (a : K)) (Or.inl hb.2)))).exists
  let x := (a : K) * b + t * b
  let y := b + t * (b / (a : K))
  have eq : x = (a : K) * y := by unfold x y; field_simp
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have : Algebra.IsAlgebraic ℤ K :=
    ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).restrictScalars ℤ⟩
  obtain ⟨n, hn, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({x,y} : Finset K)
  refine ⟨⟨n • x, hi _ (by simp)⟩, ⟨n • y, hi _ (by simp)⟩, ?_, ?_,
    primitiveScale hx n hn, primitiveScale hy n hn⟩
  · intro h
    have h' : n • y = (0 : K) := congrArg Subtype.val h
    exact (smul_ne_zero hn ht) h'
  · change n • x = (a : K) * (n • y)
    rw [eq, mul_smul_comm]

private theorem clears (x : 𝓞 K) (hx : ℚ⟮(x : K)⟯ = ⊤) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ z : 𝓞 K, (d : 𝓞 K) * z ∈ Algebra.adjoin ℤ {x} := by
  let B := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (x : K)) hx
  have e : B.gen = (x : K) := rfl
  have hi : IsIntegral ℤ B.gen := RingOfIntegers.isIntegral_coe x
  have hd : IsIntegral ℤ (Algebra.discr ℚ B.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [B.basis_eq_pow]
    exact hi.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd
  have hd0 : d ≠ 0 := by
    intro he
    apply (Algebra.discr_isUnit_of_basis ℚ B.basis).ne_zero
    rw [← hd, he, map_zero]
  refine ⟨d, hd0, fun z => ?_⟩
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) hi (RingOfIntegers.isIntegral_coe z)
  rw [← hd, algebraMap_smul, zsmul_eq_mul, e] at h
  let f := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hm : f ((d : 𝓞 K) * z) ∈ (Algebra.adjoin ℤ {x}).map f := by
    rw [AlgHom.map_adjoin, Set.image_singleton, map_mul, map_intCast]
    exact h
  obtain ⟨w, hw, hwe⟩ := hm
  exact (show w = _ from (FaithfulSMul.algebraMap_injective (𝓞 K) K) hwe) ▸ hw

private theorem primeNorm (v : FinitePlace K) (x : 𝓞 K) (d : ℤ)
    (hd : (d : 𝓞 K) ∉ v.asIdeal)
    (hc : ∀ z : 𝓞 K, (d : 𝓞 K) * z ∈ Algebra.adjoin ℤ {x})
    (m n : ℤ) (hn : (n : 𝓞 K) ∉ v.asIdeal) (hx : (n : 𝓞 K) * x + m ∈ v.asIdeal) :
    v.asIdeal.absNorm.Prime := by
  classical
  let k := 𝓞 K ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field v.asIdeal
  let f := Ideal.Quotient.mk v.asIdeal
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have : Fact p.Prime := ⟨hp⟩
  let i := ZMod.castHom (dvd_refl p) k
  let A : Subfield k := RingHom.fieldRange (K := ZMod p) (L := k) i
  have hn' : f (n : 𝓞 K) ≠ 0 := fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd' : f (d : 𝓞 K) ≠ 0 := fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hcst (l : ℤ) : f (l : 𝓞 K) ∈ A := by rw [map_intCast]; exact A.intCast_mem l
  have hfx : f x ∈ A := by
    have eq : f ((n : 𝓞 K) * x + m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [map_add, map_mul, add_eq_zero_iff_eq_neg] at eq
    have h := A.div_mem (A.neg_mem (hcst m)) (hcst n)
    rw [← eq, mul_div_cancel_left₀ _ hn'] at h
    exact h
  have hall (z : 𝓞 K) : f z ∈ A := by
    have hz : f ((d : 𝓞 K) * z) ∈ A := by
      refine Algebra.adjoin_induction (p := fun r _ => f r ∈ A) ?_ ?_ ?_ ?_ (hc z)
      · rintro _ rfl
        exact hfx
      · intro l
        exact hcst l
      · intro r s _ _ hr hs
        rw [map_add]
        exact A.add_mem hr hs
      · intro r s _ _ hr hs
        rw [map_mul]
        exact A.mul_mem hr hs
    rw [map_mul] at hz
    simpa only [mul_div_cancel_left₀ _ hd'] using A.div_mem hz (hcst d)
  have hs : Function.Surjective i := by
    intro t
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact hall z
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change (Nat.card k).Prime
  rw [← Nat.card_congr (Equiv.ofBijective i ⟨i.injective, hs⟩), Nat.card_eq_fintype_card, ZMod.card]
  exact hp

private theorem translate (x : 𝓞 K) (hx : ℚ⟮(x : K)⟯ = ⊤) :
    ∀ᶠ v : FinitePlace K in cofinite, ¬ v.asIdeal.absNorm.Prime →
      ∀ m n : ℤ, (n : 𝓞 K) ∉ v.asIdeal → (n : 𝓞 K) * x + m ∉ v.asIdeal := by
  obtain ⟨d, hd, hc⟩ := clears x hx
  have h : Ideal.span {(d : 𝓞 K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hd
  apply eventually_cofinite.mpr
  refine (Ideal.finite_factors h).subset ?_
  intro v hv
  rw [Set.mem_ofPred, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  by_contra h'
  exact hv fun hp m n hn hmem => hp (primeNorm v x d h' hc m n hn hmem)

theorem primitiveTranslate : PrimitiveTranslateStatement.{u} := by
  intro K _ _ a
  obtain ⟨x,y,hy,he,hx,hy'⟩ := representatives a
  refine ⟨x,y,hy,he,?_⟩
  filter_upwards [translate x hx, translate y hy'] with v h₁ h₂
  exact fun hp m n hn => ⟨h₁ hp m n hn, h₂ hp m n hn⟩

end Langlands.Stabilization.Ordinary.Local
