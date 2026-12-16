import Langlands.AbelianScheme.PDivisibleGroupPrimeLocalReflectionStatement
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.Geometry.FormalGroup.PDivisibleRationalInjectivity
import Mathlib.Data.Nat.Factorization.Basic

/-! # Removing the p-part of a denominator by restriction to the kernel tower -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AbelianScheme

open GroupScheme

variable {R : CommRingCat.{u}} (p : ℕ) [Fact p.Prime] {A B : AbelianScheme (Spec R)}

/-- Vanishing as a map of finite group schemes at level `e` allows division
of the abelian homomorphism by `p ^ e`. -/
theorem exists_nsmul_eq_of_pDivisibleGroup_map_app_eq_zero (e : ℕ) (a : A ⟶ B)
    (ha : ((pDivisibleGroupFunctor R p).map a).app e = 0) :
    ∃ b : A ⟶ B, p ^ e • b = a := by
  have ht : torsionMap (groupHom a) ((p ^ e : ℕ) : ℤ) = 1 := by
    rw [← pDivisibleGroupFunctor_map_app_toMul, ha]
    rfl
  have hi := GroupScheme.multiplicationIsogeny _ A.toGrp A.smooth A.proper
    A.geometricallyConnected ((p ^ e : ℕ) : ℤ)
    (Nat.cast_ne_zero.mpr (pow_ne_zero e (Fact.out : p.Prime).ne_zero))
  have hker : kernelι (GroupScheme.multiplication A.toGrp ((p ^ e : ℕ) : ℤ)) ≫
      groupHom a = 1 := by
    change torsionι A.toGrp ((p ^ e : ℕ) : ℤ) ≫ groupHom a = 1
    rw [← torsionMap_ι, ht]
    apply Grp.hom_ext
    exact MonObj.one_comp _
  let b : A ⟶ B := Additive.ofMul (IsogenyFactorization.lift hi (groupHom a) hker)
  refine ⟨b, ?_⟩
  rw [← Category.id_comp b, ← Preadditive.nsmul_comp]
  apply Additive.toMul.injective
  change groupHom (p ^ e • 𝟙 A) ≫ groupHom b = groupHom a
  rw [Tate.groupHom_nsmul_id]
  exact IsogenyFactorization.fac hi (groupHom a) hker

/-- Over any affine base, the rational abelian maps acting integrally on the
kernel tower come from prime-local homomorphisms. -/
theorem exists_homPToHom0_eq_of_integral_tower (f : Hom0 A B)
    (h : A.pDivisibleGroup p ⟶ B.pDivisibleGroup p)
    (hf : (rationalPDivisibleGroupFunctor R p).map
      (f : Rationalization.of A ⟶ Rationalization.of B) = PDivisibleGroup.RationalHom.ofHom h) :
    ∃ g : HomP p A B, homPToHom0 p A B g = f := by
  obtain ⟨n, hn, a, ha⟩ := Tate.exists_positive_integral_multiple f
  let e := n.factorization p
  let m := n / p ^ e
  have he : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hm : m.Coprime p := (Nat.coprime_ordCompl (Fact.out : p.Prime) hn.ne').symm
  have ht : (pDivisibleGroupFunctor R p).map a = n • h := by
    let : (rationalPDivisibleGroupFunctor R p).Additive := by
      unfold rationalPDivisibleGroupFunctor
      infer_instance
    let F : Hom0 A B →+ PDivisibleGroup.RationalHom (A.pDivisibleGroup p) (B.pDivisibleGroup p) :=
      (rationalPDivisibleGroupFunctor R p).mapAddHom
        (X := Rationalization.of A) (Y := Rationalization.of B)
    apply PDivisibleGroup.RationalHom.ofHom_injective
    have hF : F (Rationalization.ofHom a) = PDivisibleGroup.RationalHom.ofHom
        ((pDivisibleGroupFunctor R p).map a) := rationalPDivisibleGroupFunctor_map_homToHom0 p a
    rw [← hF, ha, map_nsmul, show F f = PDivisibleGroup.RationalHom.ofHom h from hf]
    exact (map_nsmul PDivisibleGroup.RationalHom.ofHom n h).symm
  have hz : ((pDivisibleGroupFunctor R p).map a).app e = 0 := by
    rw [ht, ← he, ← smul_smul]
    change (p ^ e • m • h).app e = 0
    rw [PDivisibleGroup.Hom.nsmul_app,
      ← Category.id_comp ((m • h).app e), ← Preadditive.nsmul_comp,
      (A.pDivisibleGroup p).level_nsmul_id_eq_zero e, Limits.zero_comp]
  obtain ⟨b, hb⟩ := exists_nsmul_eq_of_pDivisibleGroup_map_app_eq_zero p e a hz
  have hbf : homToHom0 b = m • f := by
    let : HasUniqueDiv (Hom0 A B) := .of_module_rat _
    apply nsmul_right_injective (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
    dsimp only
    rw [← map_nsmul, hb, smul_smul, he]
    exact ha
  obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p hm
  refine ⟨(↑v⁻¹ : PrimeLocalIntegers p) • homToHomP p b, ?_⟩
  rw [homPToHom0_smul, homPToHom0_homToHomP, hbf, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, ← map_natCast (PrimeLocalIntegers.toRat p), ← hv, ← map_mul, Units.inv_mul,
    map_one, one_smul]

/-- Reflection for abelian schemes over a perfect field of characteristic `p`. -/
theorem pDivisibleGroupPrimeLocalReflection : PDivisibleGroupPrimeLocalReflectionStatement.{u} := by
  intro p hp k hk hchar hperfect A B f h hf
  exact exists_homPToHom0_eq_of_integral_tower p f h hf

end Langlands.AbelianScheme
