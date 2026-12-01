import Langlands.Cohomology.ModuleComplex.TensorTotalCochainDifferential
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Differential comparison for a tensor of two cochain totals -/

noncomputable section

universe u

open CategoryTheory HomologicalComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R]
  (K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  (T : CochainComplex (ModuleCat.{u} R) ℕ)

private lemma interchange_signs {M : Type u} [AddCommGroup M] [Module R M]
    (p q a : ℕ) (x₁ x₂ x₃ x₄ : M) :
    (-1 : R) ^ (a * q) • x₁ + (-1 : R) ^ p • ((-1 : R) ^ ((a + 1) * q) • x₂) +
      (-1 : R) ^ (p + a) • ((-1 : R) ^ (a * (q + 1)) • x₃) +
      (-1 : R) ^ (p + a + q) • ((-1 : R) ^ (a * q) • x₄) =
    (-1 : R) ^ (a * q) • (x₁ + (-1 : R) ^ p • x₃ +
      (-1 : R) ^ (p + q) • (x₂ + (-1 : R) ^ a • x₄)) := by
  have heven : (-1 : R) ^ (a + a) = 1 := by rw [pow_add, ← mul_pow]; simp
  have h₂ : p + (a + 1) * q = a * q + (p + q) := by ring
  have h₃ : p + a + a * (q + 1) = a * q + p + (a + a) := by ring
  have h₄ : p + a + q + a * q = a * q + (p + q) + a := by ring
  simp only [smul_add, smul_smul, ← pow_add]
  rw [h₂, h₃, h₄, pow_add _ (a * q + p), heven, mul_one]
  abel_nf

variable (P : ∀ (p q a b n : ℕ), p + a + (q + b) = n →
    (K.X p).X a ⊗[R] (L.X q).X b →ₗ[R] T.X n)

/-- A product of cochains in two pairs of degrees is compatible with
the differential in the order of the first degrees, then the second
degrees. The comparison itself uses the sign for this change of order. -/
theorem tensorTotalComparison_comm (n : ℕ)
    (e : (tensorOfTotals K L).X n ≃ₗ[R] T.X n)
    (e' : (tensorOfTotals K L).X (n + 1) ≃ₗ[R] T.X (n + 1))
    (h₀ : ∀ p q a b h (x : (K.X p).X a) (y : (L.X q).X b),
      e (tensorTotalInclusion K L p q a b n h x y) = (-1 : R) ^ (a * q) •
        P p q a b n h (x ⊗ₜ[R] y))
    (h₁ : ∀ p q a b h (x : (K.X p).X a) (y : (L.X q).X b),
      e' (tensorTotalInclusion K L p q a b (n + 1) h x y) = (-1 : R) ^ (a * q) •
        P p q a b (n + 1) h (x ⊗ₜ[R] y))
    (hd : ∀ p q a b (h : p + a + (q + b) = n) (x : (K.X p).X a) (y : (L.X q).X b),
      T.d n (n + 1) (P p q a b n h (x ⊗ₜ[R] y)) =
        P (p + 1) q a b (n + 1) (by omega) ((K.d p (p + 1)).f a x ⊗ₜ[R] y) +
        (-1 : R) ^ p • P p (q + 1) a b (n + 1) (by omega) (x ⊗ₜ[R] (L.d q (q + 1)).f b y) +
        (-1 : R) ^ (p + q) •
          (P p q (a + 1) b (n + 1) (by omega) ((K.X p).d a (a + 1) x ⊗ₜ[R] y) +
            (-1 : R) ^ a • P p q a (b + 1) (n + 1) (by omega) (x ⊗ₜ[R] (L.X q).d b (b + 1) y))) :
    (tensorOfTotals K L).d n (n + 1) ≫ e'.toModuleIso.hom =
      e.toModuleIso.hom ≫ T.d n (n + 1) := by
  apply tensorOfTotals_hom_ext K L n
  intro p q a b h x y
  change e' ((tensorOfTotals K L).d n (n + 1) (tensorTotalInclusion K L p q a b n h x y)) =
    T.d n (n + 1) (e (tensorTotalInclusion K L p q a b n h x y))
  rw [tensorTotalInclusion_d, h₀ p q a b h, map_smul, hd p q a b h]
  simp only [map_add, map_smul, h₁]
  exact interchange_signs p q a _ _ _ _

section ProductRows

variable (C : ℕ → HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  (ι : ∀ p q m n : ℕ, p + q + m = n → (((C m).X p).X q ⟶ T.X n))
  (dForm : ∀ m : ℕ, m ≤ 2 → (C m ⟶ C (m + 1)))
  (mul : ∀ p q a b : ℕ, (K.X p).X a ⊗[R] (L.X q).X b →ₗ[R] ((C (a + b)).X p).X q)

/-- Transport a term of a row along an equality of row degrees. -/
def productRowDegreeEquiv (p q : ℕ) {m m' : ℕ} (h : m = m') :
    ((C m).X p).X q ≃ₗ[R] ((C m').X p).X q := by
  subst m'
  exact LinearEquiv.refl _ _

private lemma inclusion_productRowDegreeEquiv (p q n : ℕ) {m m' : ℕ} (he : m = m')
    (hn : p + q + m = n) (z : ((C m).X p).X q) :
    ι p q m' n (by omega) (productRowDegreeEquiv C p q he z) = ι p q m n hn z := by
  subst m'
  rfl

/-- The unsigned product of factor terms included in the regrouped
total degree. -/
def cochainProductToTotal (p q a b n : ℕ) (h : p + a + (q + b) = n) :
    (K.X p).X a ⊗[R] (L.X q).X b →ₗ[R] T.X n :=
  (ι p q (a + b) n (by omega)).hom.comp (mul p q a b)

local notation "product" => cochainProductToTotal K L T C ι mul

/-- The differential of an included product follows from the three
directions of the iterated total differential and the exterior
Leibniz identity in the form direction. -/
theorem cochainProductToTotal_d
    (hι : ∀ p q m n (h : p + q + m = n) (hm : m ≤ 2) (z : ((C m).X p).X q),
      T.d n (n + 1) (ι p q m n h z) =
        ι (p + 1) q m (n + 1) (by omega) (((C m).d p (p + 1)).f q z) +
        (-1 : R) ^ p • ι p (q + 1) m (n + 1) (by omega) (((C m).X p).d q (q + 1) z) +
        (-1 : R) ^ (p + q) • ι p q (m + 1) (n + 1) (by omega) (((dForm m hm).f p).f q z))
    (p q a b n : ℕ) (h : p + a + (q + b) = n) (hm : a + b ≤ 2)
    (x : (K.X p).X a) (y : (L.X q).X b)
    (h₁ : ((C (a + b)).d p (p + 1)).f q (mul p q a b (x ⊗ₜ[R] y)) =
      mul (p + 1) q a b ((K.d p (p + 1)).f a x ⊗ₜ[R] y))
    (h₂ : ((C (a + b)).X p).d q (q + 1) (mul p q a b (x ⊗ₜ[R] y)) =
      mul p (q + 1) a b (x ⊗ₜ[R] (L.d q (q + 1)).f b y))
    (h₃ : ((dForm (a + b) hm).f p).f q (mul p q a b (x ⊗ₜ[R] y)) =
      productRowDegreeEquiv C p q (Nat.succ_add a b)
        (mul p q (a + 1) b ((K.X p).d a (a + 1) x ⊗ₜ[R] y)) +
      (-1 : R) ^ a • (show ((C (a + b + 1)).X p).X q from
        mul p q a (b + 1) (x ⊗ₜ[R] (L.X q).d b (b + 1) y))) :
    T.d n (n + 1) (product p q a b n h (x ⊗ₜ[R] y)) =
      product (p + 1) q a b (n + 1) (by omega) ((K.d p (p + 1)).f a x ⊗ₜ[R] y) +
      (-1 : R) ^ p • product p (q + 1) a b (n + 1) (by omega) (x ⊗ₜ[R] (L.d q (q + 1)).f b y) +
      (-1 : R) ^ (p + q) •
        (product p q (a + 1) b (n + 1) (by omega) ((K.X p).d a (a + 1) x ⊗ₜ[R] y) +
          (-1 : R) ^ a • product p q a (b + 1) (n + 1) (by omega) (x ⊗ₜ[R] (L.X q).d b (b + 1) y)) := by
  simp only [cochainProductToTotal, LinearMap.comp_apply]
  rw [hι p q (a + b) n (by omega) hm, h₁, h₂, h₃, map_add, map_smul,
    inclusion_productRowDegreeEquiv T C ι p q (n + 1) (Nat.succ_add a b) (by omega)]
  rfl

end ProductRows

end Langlands.Cohomology.ModuleComplex
