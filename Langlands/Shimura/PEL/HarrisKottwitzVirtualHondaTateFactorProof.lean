import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateFactor
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateImageProof
import Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple
import Langlands.AbelianScheme.HomFiniteFreeFieldProof

/-! # Selecting the image of the complementary polynomial -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme Polynomial
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem cofactor {R : Type} [Ring R] [Algebra ℚ R] {y c : R} (hy : IsIntegral ℚ y)
    (hc : Commute c y) {z : ℂ} (hz : IsIntegral ℚ z) (h : aeval z (minpoly ℚ y) = 0) :
    ∃ x : R, x ≠ 0 ∧ Commute c x ∧ aeval y (minpoly ℚ z) * x = 0 := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ z h
  have hn : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ minpoly.ne_zero hy : minpoly ℚ z * Q ≠ 0)
  refine ⟨aeval y Q, ?_, ?_, by rw [← map_mul, ← hQ, minpoly.aeval]⟩
  · intro hzero
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ y hzero) hn
    rw [hQ, natDegree_mul (minpoly.ne_zero hz) hn] at hle
    have := minpoly.natDegree_pos hz
    omega
  · clear hQ hn
    induction Q using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact (Algebra.commutes a c).symm
    | add f g hf hg => rw [map_add]; exact hf.add_right hg
    | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact ih.mul_right hc

variable {k : Type} [Field k] {A B : AbelianScheme (Spec (.of k))}

private theorem poly_intertwine (j : B ⟶ A) (x : End0 A) (y : End0 B)
    (h : y.asHom ≫ Rationalization.inclusion.map j = Rationalization.inclusion.map j ≫ x.asHom)
    (P : ℚ[X]) : (aeval y P).asHom ≫ Rationalization.inclusion.map j =
      Rationalization.inclusion.map j ≫ (aeval x P).asHom := by
  induction P using Polynomial.induction_on with
  | C a =>
    erw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      CategoryTheory.End.smul_asHom, CategoryTheory.End.smul_asHom, Linear.smul_comp,
      Linear.comp_smul, CategoryTheory.End.one_asHom, CategoryTheory.End.one_asHom,
      Category.id_comp]
  | add f g hf hg =>
    simp only [map_add, CategoryTheory.End.add_asHom, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]
  | monomial n a ih =>
    erw [pow_succ, ← mul_assoc, map_mul (aeval y), map_mul (aeval x), aeval_X, aeval_X,
      CategoryTheory.End.mul_asHom, CategoryTheory.End.mul_asHom, Category.assoc, ih,
      ← Category.assoc, h, Category.assoc]

private theorem on_image (q : A ⟶ B) (j : B ⟶ A) (hq : Surjective (hom q))
    (hj : IsClosedImmersion (hom j)) (x : End0 A) (y : End0 B)
    (h : y.asHom ≫ Rationalization.inclusion.map j = Rationalization.inclusion.map j ≫ x.asHom)
    (P : ℚ[X]) (hP : aeval x P * endToEnd0 A (CategoryTheory.End.of (q ≫ j)) = 0) :
    aeval y P = 0 := by
  have hz : (Rationalization.inclusion.map q ≫ Rationalization.inclusion.map j) ≫
      (aeval x P).asHom = 0 := by
    rw [← Functor.map_comp]
    exact congrArg CategoryTheory.End.asHom hP
  obtain ⟨s, m, hm, hs⟩ := surjectiveHomQuasiSection k A B q hq
  have ht := congrArg (fun t => Rationalization.inclusion.map s ≫ t) hz
  erw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hs, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp, Preadditive.nsmul_comp,
    Limits.comp_zero, ← Nat.cast_smul_eq_nsmul ℚ] at ht
  have he := (smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hm.ne')
  rw [← poly_intertwine j x y h] at he
  obtain ⟨t, n, hn, hr⟩ := exists_quasiRetraction_of_isClosedImmersion j
  have hzero := congrArg (fun l => l ≫ Rationalization.inclusion.map t) he
  erw [Category.assoc, ← Functor.map_comp, hr, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    Preadditive.comp_nsmul, Category.comp_id, Limits.zero_comp] at hzero
  apply CategoryTheory.End.ext
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hn.ne')

variable [Finite k]

private abbrev twist (p : ℕ) [Fact p.Prime] (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) :=
  endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)

private theorem twist_intertwine (p : ℕ) [Fact p.Prime] (j : B ⟶ A)
    (u : (EndP p A)ˣ) (w : (EndP p B)ˣ)
    (h : comp0 B B A (endPToEnd0 p B w).asHom (homToHom0 j) =
        comp0 B A A (homToHom0 j) (endPToEnd0 p A u).asHom) :
    (twist p B w).asHom ≫ Rationalization.inclusion.map j =
      Rationalization.inclusion.map j ≫ (twist p A u).asHom := by
  change (endPToEnd0 p B w).asHom ≫ Rationalization.inclusion.map j =
    Rationalization.inclusion.map j ≫ (endPToEnd0 p A u).asHom at h
  change (Rationalization.inclusion.map (fieldFrobenius B).asHom ≫ _) ≫ _ =
    _ ≫ Rationalization.inclusion.map (fieldFrobenius A).asHom ≫ _
  rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, fieldFrobenius_naturality,
    Functor.map_comp, Category.assoc]

theorem virtualFiniteFactor (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) (z : ℂ) :
    VirtualFiniteFactorStatement p A u z := by
  intro hz hroot
  let := (homFiniteFreeField k A A).2
  let : Module.Finite ℚ (Hom0 A A) := inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (A ⟶ A)))
  let : Module.Finite ℚ (End0 A) := Module.Finite.equiv
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).symm
  have hy : _root_.IsIntegral ℚ (twist p A u) := IsIntegral.of_finite ℚ _
  have hc : Commute (endPToEnd0 p A u) (twist p A u) :=
    (Commute.refl _).mul_right (Subalgebra.mem_center_iff.mp (frobeniusInCenter A).property _)
  obtain ⟨x, hx, hu, hxP⟩ := cofactor hy hc hz hroot
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple x.asHom
  have hf' : endToEnd0 A (CategoryTheory.End.of f) = (a : ℚ) • x := by
    apply CategoryTheory.End.ext
    rw [CategoryTheory.End.smul_asHom, Int.cast_smul_eq_zsmul]
    exact hf
  obtain ⟨B, q, j, hq, hj, hfac⟩ := schematicImageFactorization f
  obtain ⟨w, hw⟩ := virtualStableImage p q j u hq hj (by
    rw [hfac, hf']
    exact hu.smul_right _)
  have hB : Nontrivial (End0 B) := by
    apply nontrivial_of_ne (1 : End0 B) 0
    intro hzero
    have hi : 𝟙 (Rationalization.inclusion.obj B) = 0 := congrArg CategoryTheory.End.asHom hzero
    have hcomp : Rationalization.inclusion.map q ≫ Rationalization.inclusion.map j =
        (a : ℚ) • x.asHom := by
      rw [← Functor.map_comp, hfac, Int.cast_smul_eq_zsmul]
      exact hf
    have hnull : (a : ℚ) • x.asHom = 0 := by
      erw [← hcomp, ← Category.id_comp (Rationalization.inclusion.map j), hi,
        Limits.zero_comp, Limits.comp_zero]
    exact hx (CategoryTheory.End.ext ((smul_eq_zero.mp hnull).resolve_left (by exact_mod_cast ha)))
  refine ⟨B, w, hB, Eq.symm ((minpoly.eq_iff_aeval_minpoly_eq_zero hz).mpr ?_)⟩
  apply on_image q j hq hj (twist p A u) (twist p B w) (twist_intertwine p j u w hw)
  rw [hfac, hf', mul_smul_comm, hxP, smul_zero]

end Langlands.Shimura.PEL.KottwitzPointCount
