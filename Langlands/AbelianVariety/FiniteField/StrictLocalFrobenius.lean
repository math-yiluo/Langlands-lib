import Langlands.AbelianScheme.Tate.PrimeMonodromyBaseChange
import Langlands.AbelianScheme.Tate.StrictLocalPrimeSpecialization
import Langlands.AbelianVariety.FiniteField.RationalFrobeniusMonodromy

/-! # Frobenius on the rational prime Tate module after strict local specialization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.AbelianVariety

section PointEquality

variable {S : Scheme.{u}} {Ξ : Type u} [Field Ξ]
  {s t : Spec (.of Ξ) ⟶ S} (e : s = t)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (ht : ∀ Y : Cover S, Finite (Fiber t Y))
  (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (a : Spec (.of Ξ) ≅ Spec (.of Ξ))
  (has : a.hom ≫ s = s) (hat : a.hom ≫ t = t)

private def rationalPointEqComparison :
    {E : Rational A (Over.mk s) p ≃ₗ[ℚ_[p]] Rational A (Over.mk t) p //
      ∀ x, E (rationalMonodromy s hs torsionFiniteEtale A p hu
          (pointPrecompositionAut (hs := hs) has)⁻¹ x) =
        rationalMonodromy t ht torsionFiniteEtale A p hu
          (pointPrecompositionAut (hs := ht) hat)⁻¹ (E x)} := by
  subst t
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

end PointEquality

variable {S : Scheme.{u}} (R : Type u) [CommRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)]

local notation "T" => Spec (CommRingCat.of R)

variable (q : T ⟶ S) {Ω k : Type u} [Field Ω] [Field k] [Fintype k]
  (s : Spec (.of Ω) ⟶ T) (t : Spec (.of (AlgebraicClosure k)) ⟶ T)
  (b : Spec (.of k) ⟶ S) (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (hp : (p : k) ≠ 0)
  (hs : ∀ Y : Cover S, Finite (Fiber (s ≫ q) Y))
  (ht : ∀ Y : Cover S, Finite (Fiber (t ≫ q) Y))
  (hb : ∀ Y : Cover S, Finite (Fiber (Spec.algebraMap k (AlgebraicClosure k) ≫ b) Y))

local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Vₖ" => Rational ((AbelianScheme.baseChange b).obj A) (Over.mk sₖ) p

/-- Inverse monodromy at a field point of a common strictly henselian
local lift is identified with a power of scheme Frobenius on the fibre
over the finite field, when the automorphism on the special point is
the corresponding power of geometric Frobenius. -/
def rationalStrictLocalFrobeniusIntertwiner
    (htb : t ≫ q = sₖ ≫ b) {d : T ⟶ T} (hd : d ≫ q = q)
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} (ha : a.hom ≫ s = s ≫ d)
    (has : a.hom ≫ (s ≫ q) = s ≫ q)
    (m : ℕ) (hdt : (specGeometricFrobenius k ^ m).asIso.hom ≫ t = t ≫ d) :
    {E : Rational A (Over.mk (s ≫ q)) p ≃ₗ[ℚ_[p]] Vₖ //
      ∀ x, E (rationalMonodromy (s ≫ q) hs torsionFiniteEtale A p hu
          (pointPrecompositionAut (hs := hs) has)⁻¹ x) =
        (rationalTateFrobenius ((AbelianScheme.baseChange b).obj A) p ^ m) (E x)} := by
  let σ := (specGeometricFrobenius k ^ m).asIso
  have htfix : σ.hom ≫ (t ≫ q) = t ≫ q := by
    rw [← Category.assoc, hdt, Category.assoc, hd]
  have hkfix : σ.hom ≫ sₖ = sₖ := by
    rw [show σ.hom = _ from specGeometricFrobenius_pow_hom k m]
    exact Over.w (Scheme.specAlgebraicClosureMap
      ((FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) ^ m).toAlgHom)
  have hbfix : σ.hom ≫ (sₖ ≫ b) = sₖ ≫ b := by
    rw [← Category.assoc, hkfix]
  have hpu : IsUnit (p : Γ(Spec (.of k), ⊤)) := by
    simpa using hp.isUnit.map (Scheme.ΓSpecIso (.of k)).inv.hom
  let E := rationalStrictLocalSpecialization R q s t hs ht torsionFiniteEtale A p hu
  let C := rationalPointEqComparison htb ht hb A p hu σ htfix hbfix
  let B := rationalBaseChange b A (Over.mk sₖ) p
  refine ⟨E.trans (C.val.trans B.symm), ?_⟩
  intro x
  have h₁ := rationalStrictLocalSpecialization_monodromy R q s t hs ht torsionFiniteEtale A p hu
    hd ha hdt has htfix (-1 : ℤ) x
  simp only [zpow_neg_one] at h₁
  have h₃ := rationalBaseChange_pointPrecomposition b sₖ (geometricFiberFinite sₖ) hb
    torsionFiniteEtale A p hu (primePower_isUnit p hpu) hkfix hbfix (-1 : ℤ)
    (B.symm (C.val (E x)))
  simp only [zpow_neg_one] at h₃
  change B _ = rationalMonodromy (sₖ ≫ b) hb torsionFiniteEtale A p hu
    (pointPrecompositionAut (hs := hb) hbfix)⁻¹ (B (B.symm (C.val (E x)))) at h₃
  rw [B.apply_symm_apply] at h₃
  have hF := rationalMonodromy_inv_pointGeometricFrobenius ((AbelianScheme.baseChange b).obj A)
    p hp hpu m (geometricFiberFinite sₖ) hkfix
  change B.symm (C.val (E (rationalMonodromy (s ≫ q) hs torsionFiniteEtale A p hu
      (pointPrecompositionAut (hs := hs) has)⁻¹ x))) =
    (rationalTateFrobenius ((AbelianScheme.baseChange b).obj A) p ^ m) (B.symm (C.val (E x)))
  change E _ = _ at h₁
  rw [h₁, C.property]
  apply B.injective
  rw [LinearEquiv.apply_symm_apply, ← hF]
  exact h₃.symm

end Langlands.AbelianScheme.Tate.PrimeAdic
