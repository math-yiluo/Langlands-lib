import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.HarrisKottwitzRationalClassChange
import Langlands.TraceFormula.RigidOrbitalIntegral

/-! # The rational conjugacy fiber over a real and a finite adelic class -/

noncomputable section

open NumberField MeasureTheory
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points s ℝ
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints s
local notation "H" => QuotientPoints s
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal

/-- The indices in the geometric expansion with the prescribed ordinary real
and finite adelic conjugacy classes. -/
def GeometricSide.realFiniteFiber {m : Measure H} {f : G → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s m f φ) (x : G) (y : Gf) :
    Finset (Fin S.count) :=
  Finset.univ.filter fun i => IsConj (atReal (S.rep i)) x ∧ IsConj (atFinite (S.rep i)) y

omit [IsScalarTower E F A] in
@[simp]
theorem GeometricSide.mem_realFiniteFiber {m : Measure H} {f : G → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s m f φ) (x : G) (y : Gf) (i : Fin S.count) :
    i ∈ S.realFiniteFiber D x y ↔
      IsConj (atReal (S.rep i)) x ∧ IsConj (atFinite (S.rep i)) y := by
  simp [GeometricSide.realFiniteFiber]

omit [Module.Finite ℚ A] in
private theorem scalarPoint_mul_conj_normalized (z : normOne s) (x : G) :
    scalarPoint s (scale s x) * ((z⁻¹ * normalized s x * z).val) =
      z.val⁻¹ * x * z.val := by
  rw [← normalized_conj D, ← scale_conj D z.val x, scalarPoint_mul_normalized]

omit [Module.Finite ℚ A] in
private theorem exists_ne_zero_orbitTest (f : G → ℂ) (φ : Gf → ℂ)
    (γ : (s).similitudes) {x : G} {y : Gf}
    (hx : IsConj (atReal γ) x) (hy : IsConj (atFinite γ) y)
    (ν : Measure (orbitalQuotient D x))
    (νf : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Gf) y)))
    (hreal : orbitalIntegral (normalized s x) ν (orbitalTest D x f) ≠ 0)
    (hfinite : orbitalIntegral y νf φ ≠ 0) :
    ∃ z : H, orbitTest s f φ γ (z⁻¹ * rationalPoint s γ * z) ≠ 0 := by
  have hr : ∃ t : normOne s, orbitalTest D x f (t⁻¹ * normalized s x * t) ≠ 0 := by
    by_contra! h
    exact hreal (orbitalIntegral_eq_zero_of_forall (normalized s x) (orbitalTest D x f) h ν)
  have hf : ∃ v : Gf, φ (v⁻¹ * y * v) ≠ 0 := by
    by_contra! h
    exact hfinite (orbitalIntegral_eq_zero_of_forall y φ h νf)
  obtain ⟨t, ht⟩ := hr
  obtain ⟨v, hv⟩ := hf
  obtain ⟨u, hu⟩ := exists_normOne_conjugator D hx
  obtain ⟨k, hk⟩ := isConj_iff.mp hy
  refine ⟨(u * t, k⁻¹ * v), ?_⟩
  change f (scalarPoint s (scale s (atReal γ)) *
    (((u * t)⁻¹ * normalized s (atReal γ) * (u * t)).val)) *
    φ ((k⁻¹ * v)⁻¹ * atFinite γ * (k⁻¹ * v)) ≠ 0
  rw [scalarPoint_mul_conj_normalized]
  have h₁ : f (t.val⁻¹ * x * t.val) ≠ 0 := by
    simpa only [orbitalTest, scalarPoint_mul_conj_normalized] using ht
  have h₂ : (k⁻¹ * v)⁻¹ * atFinite γ * (k⁻¹ * v) = v⁻¹ * y * v := by
    rw [← hk]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [h₂]
  exact mul_ne_zero (by simpa only [hu, Subgroup.coe_mul, mul_inv_rev, mul_assoc] using h₁) hv

/-- If both local orbital integrals are nonzero, the geometric expansion
enumerates every rational conjugacy class with those two local classes. -/
theorem GeometricSide.card_realFiniteFiber {m : Measure H} {f : G → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s m f φ) (x : G) (y : Gf)
    (ν : Measure (orbitalQuotient D x))
    (νf : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Gf) y)))
    (hreal : orbitalIntegral (normalized s x) ν (orbitalTest D x f) ≠ 0)
    (hfinite : orbitalIntegral y νf φ ≠ 0) :
    (S.realFiniteFiber D x y).card = Nat.card (D.RationalClassesAtRealAndFinite x y) := by
  let e (i : S.realFiniteFiber D x y) : D.RationalClassesAtRealAndFinite x y :=
    Quotient.mk _ ⟨S.rep i.val, (S.mem_realFiniteFiber D x y i.val).mp i.property⟩
  have hinj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    exact S.distinct i.val j.val (Quotient.exact h)
  have hsurj : Function.Surjective e := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨i, hi⟩ := S.covers a.val
        (exists_ne_zero_orbitTest D f φ a.val a.property.1 a.property.2 ν νf hreal hfinite)
      have hm : i ∈ S.realFiniteFiber D x y :=
        (S.mem_realFiniteFiber D x y i).mpr
          ⟨((atReal).map_isConj hi).trans a.property.1,
            ((atFinite).map_isConj hi).trans a.property.2⟩
      exact ⟨⟨i, hm⟩, Quotient.sound hi⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)

end Langlands.Shimura.KottwitzGlobal
