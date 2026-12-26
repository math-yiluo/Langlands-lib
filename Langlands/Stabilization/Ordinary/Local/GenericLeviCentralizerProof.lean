import Langlands.Stabilization.Ordinary.Local.GenericLeviCentralizer
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.CentralizerRestriction
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Full centralizers of generic translates in a cocharacter Levi -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Filter Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open GeneralLinear

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local
namespace CentralizerCalculation

variable {k : Type u} [Field k] {I : Type} [Fintype I] [DecidableEq I]

private theorem avoidPower (n : ℕ) (hn : 0 < n) (a : k) :
    ∀ᶠ t : kˣ in cofinite, (t : k) ^ n ≠ a := by
  classical
  apply eventually_cofinite.mpr
  refine ((Polynomial.nthRoots n a).toFinset.finite_toSet.preimage
    ((show Function.Injective (Units.val : kˣ → k) from Units.val_injective).injOn)).subset ?_
  intro t ht
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (not_not.mp ht))

private theorem avoidWeight (d : ℤ) (hd : d ≠ 0) (a : k) :
    ∀ᶠ t : kˣ in cofinite, ((t ^ d : kˣ) : k) ≠ a := by
  cases d with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hd (by rw [h]; rfl))
    simpa using avoidPower n hn a
  | negSucc n =>
    simpa [zpow_negSucc, inv_pow] using
      (inv_injective (G := kˣ)).tendsto_cofinite.eventually (avoidPower (n+1) (by omega) a)

section Projection
variable {R : Type u} [CommRing R] [Algebra k R] (e : I → ℤ) (d : ℤ) (l : R →ₗ[k] k)

/-- Recover a single weight from a matrix over any coefficient algebra. -/
private def extractWeight (X : GL I R) : Matrix I I k :=
  Matrix.of fun i j => if e j - e i = d then l (X i j) else 0

private theorem extract_left (A : GL I k) (hA : A ∈ blockLeviSubgroup k e) (X : GL I R) :
    extractWeight e d l (Matrix.GeneralLinearGroup.map (algebraMap k R) A * X) =
      (A : Matrix I I k) * extractWeight e d l X := by
  ext i j
  simp only [extractWeight, Matrix.of_apply, Units.val_mul, Matrix.mul_apply, map_sum,
    Matrix.GeneralLinearGroup.map_apply]
  rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : e i = e r
  · rw [h, ← Algebra.smul_def, map_smul, smul_eq_mul]
    split <;> simp
  · simp [hA i r h]

private theorem extract_right (A : GL I k) (hA : A ∈ blockLeviSubgroup k e) (X : GL I R) :
    extractWeight e d l (X * Matrix.GeneralLinearGroup.map (algebraMap k R) A) =
      extractWeight e d l X * (A : Matrix I I k) := by
  ext i j
  simp only [extractWeight, Matrix.of_apply, Units.val_mul, Matrix.mul_apply, map_sum,
    Matrix.GeneralLinearGroup.map_apply]
  rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : e r = e j
  · rw [h, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    split <;> simp
  · simp [hA r j h]

private theorem extract_conjugate (t : kˣ) (X : GL I R) :
    extractWeight e d l (Matrix.GeneralLinearGroup.map (algebraMap k R)
      (diagonalUnits k e t⁻¹) * X *
      (Matrix.GeneralLinearGroup.map (algebraMap k R) (diagonalUnits k e t⁻¹))⁻¹) =
      ((t ^ d : kˣ) : k) • extractWeight e d l X := by
  ext i j
  simp only [extractWeight, Matrix.of_apply, Matrix.smul_apply, map_diagonalUnits,
    diagonalUnits_conj_apply]
  split_ifs with h
  · rw [← h, ← map_zpow, ← map_inv, inv_inv, ← map_zpow, inv_zpow, zpow_sub, Units.val_mul]
    change l (algebraMap k R _ * X i j * algebraMap k R _) = _
    rw [mul_comm _ (algebraMap k R _), ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      map_smul, mul_smul]
  · exact (smul_zero _).symm

end Projection

/-- The finite exceptional set is independent of the coefficient algebra. -/
private theorem genericBlock (e : I → ℤ) (A : GL I k) (hA : A ∈ blockLeviSubgroup k e) :
    ∀ᶠ t : kˣ in cofinite, ∀ (R : Type u) [CommRing R] (f : k →+* R) (X : GL I R),
      Commute X (Matrix.GeneralLinearGroup.map f (diagonalUnits k e t * A)) →
        X ∈ blockLeviSubgroup R e := by
  let L : Module.End k (Matrix I I k) := (LinearMap.mulRight k (↑A⁻¹ : Matrix I I k)).comp
    (LinearMap.mulLeft k (↑A : Matrix I I k))
  have good : ∀ᶠ t : kˣ in cofinite, ∀ i j, e i ≠ e j →
      ¬ L.HasEigenvalue ((t ^ (e j - e i) : kˣ) : k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : e i = e j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    let : Finite {a // L.HasEigenvalue a} := L.finite_hasEigenvalue
    have h : ∀ᶠ t : kˣ in cofinite, ∀ a : {a // L.HasEigenvalue a},
        ((t ^ (e j - e i) : kˣ) : k) ≠ a.val :=
      eventually_all.mpr fun a => avoidWeight _ (sub_ne_zero.mpr (Ne.symm hij)) a.val
    filter_upwards [h] with t ht _ he
    exact ht ⟨_, he⟩ rfl
  filter_upwards [good] with t ht R _ f X hX i j hij
  let : Algebra k R := f.toAlgebra
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hn
  apply ht i j hij
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := extractWeight e (e j - e i) l X)
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    change (A : Matrix I I k) * extractWeight _ _ _ X * (↑A⁻¹ : Matrix I I k) = _
    rw [← extract_left _ _ _ _ hA, ← extract_right _ _ _ _ ((blockLeviSubgroup k e).inv_mem hA),
      ← extract_conjugate]
    congr 1
    rw [map_inv, map_inv, map_inv, inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc,
      mul_assoc, eq_inv_mul_iff_mul_eq]
    rw [map_mul] at hX
    rw [show algebraMap k R = f from rfl]
    simpa only [mul_assoc] using hX.eq.symm
  · intro h
    exact hl (by simpa [extractWeight] using congrArg (fun M : Matrix I I k => M i j) h)

variable {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem pullbackMatrix (ρ : MatrixRepresentation G I) (T : Over (Spec (CommRingCat.of k))) (x : rationalPoints G) :
    ρ.pointMatrix T (toUnit T ≫ x) =
      Matrix.GeneralLinearGroup.map ((toUnit T).left.appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) (ρ.rationalMatrix x) := by
  rw [MatrixRepresentation.pointMatrix_naturality]
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
  change _ = (toUnit T).left.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv
    ((Scheme.ΓSpecIso (CommRingCat.of k)).hom _))
  rw [CategoryTheory.Iso.hom_inv_id_apply]
  rfl

private theorem shiftedCentralizerLe (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (x : rationalPoints G)
    (hx : x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
    (ρ : MatrixRepresentation G I) [Mono ρ.hom.hom] (e : I → ℤ)
    (he : χ ≫ ρ = diagonalCocharacter I (CommRingCat.of k) e) :
    ∀ᶠ t : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp in cofinite,
      G.pointCentralizer (rationalPoints.map χ t * x) ≤ Dynamic.centralizer χ := by
  have hb := (Dynamic.mem_centralizer_comp_iff ρ χ x).mpr hx
  rw [he, centralizer_diagonalCocharacter] at hb
  have hA : ρ.rationalMatrix x ∈ blockLeviSubgroup k e :=
    map_mem_blockLeviSubgroup e (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom hb
  let u := Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))
  filter_upwards [u.injective.tendsto_cofinite.eventually
    (genericBlock e (ρ.rationalMatrix x) hA)] with t ht T y hy
  apply (Dynamic.mem_centralizer_comp_iff ρ χ y).mp
  rw [he, centralizer_diagonalCocharacter]
  change ρ.pointMatrix T y ∈ blockLeviSubgroup _ e
  have ht' : ρ.rationalMatrix (rationalPoints.map χ t) = diagonalUnits k e (u t) := by
    rw [MatrixRepresentation.rationalMatrix_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, he, pointsEquiv_diagonalCocharacter]
    exact map_diagonalUnits e (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
      (Gm.pointsEquiv _ _ t)
  rw [mem_pointCentralizer] at hy
  have h := congrArg (ρ.pointMatrix T) hy
  rw [map_mul, map_mul, pullbackMatrix, map_mul (ρ.rationalMatrix), ht'] at h
  exact ht _ _ _ h

end CentralizerCalculation

open CentralizerCalculation

/-- For all but finitely many parameters the full centralizer is computed in the Levi. -/
theorem genericLeviCentralizer : GenericLeviCentralizerStatement.{u} := by
  intro k _ G _ _ χ x hx
  obtain ⟨n, ρ₀, hρ₀⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  obtain ⟨g, e, hg⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter (χ ≫ ρ₀)
  let c := innerIso (groupScheme (Fin n) (CommRingCat.of k)) (baseOfMatrix (CommRingCat.of k) g)
  let ρ := ρ₀ ≫ c.hom
  have : IsClosedImmersion ρ.hom.hom.left := hρ₀.comp_iso c
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have he : χ ≫ ρ = diagonalCocharacter _ _ e := by simpa only [Category.assoc] using hg
  filter_upwards [shiftedCentralizerLe χ x hx ρ e he] with t ht
  have hc : Dynamic.centralizer χ ≤ G.pointCentralizer (rationalPoints.map χ t) := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer]
    intro T y hy
    rw [mem_pointCentralizer, rationalPoints.map_apply]
    simpa only [Category.id_comp, Category.assoc] using (hy T (𝟙 T) (toUnit T ≫ t)).eq
  apply le_antisymm
  · intro T y hy
    refine ⟨ht T hy, ?_⟩
    change y ∈ (G.pointCentralizer x).carrier T
    have h := hc T (ht T hy)
    rw [mem_pointCentralizer] at h hy ⊢
    rw [MonObj.comp_mul, ← mul_assoc, h, mul_assoc, mul_assoc] at hy
    exact mul_left_cancel hy
  · intro T y hy
    have h := hc T hy.1
    have h' : y ∈ (G.pointCentralizer x).carrier T := hy.2
    rw [mem_pointCentralizer] at h h' ⊢
    rw [MonObj.comp_mul, ← mul_assoc, h, mul_assoc, h', mul_assoc]

end Langlands.Stabilization.Ordinary.Local
