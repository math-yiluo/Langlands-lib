import Langlands.BruhatTits.Bruhat.GeneralLinearRecoveryStatement
import Langlands.GroupScheme.Absolute.GeneralLinearBorelProof
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.Rational.GeneralLinearGenericCentralizer
import Langlands.GroupScheme.Rational.GeneralLinearIndexing
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Recovery of upper triangular Bruhat factorization for `GL_N` -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.GroupScheme.GeneralLinear
open Langlands.GroupScheme.GeneralLinear.UpperTriangular

namespace Langlands.BruhatTits.Bruhat

set_option maxHeartbeats 1000000 in
theorem generalLinearUpperBruhatRecovery : GeneralLinearUpperBruhatRecoveryStatement.{u} := by
  intro hBruhat k _ N g
  let R := CommRingCat.of k
  let G := groupScheme (Fin N) R
  let i := diagonalTorus (Fin N) R
  let weight : Fin N → ℤ := fun j => -(j.val : ℤ)
  let ν := cocharacterOfWeights k weight
  let e := rationalPointsEquiv N R
  have hweight : StrictAnti weight := by
    intro a b hab
    exact neg_lt_neg (by exact_mod_cast hab)
  have hν : IsGenericCocharacter i ν := by
    apply (isGenericCocharacter_diagonalTorus_iff k ν).2
    rw [cocharacterCoordEquiv_cocharacterOfWeights]
    exact hweight.injective
  have hG := isConnectedReductive_generalLinear k (Fin N)
  let P := (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i)).carrier (Over.mk (𝟙 (Spec R)))
  have hbruhat := hBruhat k G hG _ i (isMaximalSplitTorus_diagonalTorus k) ν hν
  obtain ⟨n, hn, p, hp, q, hq, hg⟩ := hbruhat.1 (e.symm g)
  let m : normalizerPoints i := ⟨n, hn⟩
  obtain ⟨w, hw⟩ := exists_permutationAction_eq_weylAction k m
  let σ := permNormalizer k w
  have hc : ((m * σ⁻¹ : normalizerPoints i) : Over.mk (𝟙 (Spec R)) ⟶ G.X) ∈
      centralizerPoints i := by
    apply mem_centralizerPoints_of_weylAction_eq_one k (m := m * σ⁻¹)
    rw [map_mul, map_inv, ← hw, weylAction_permNormalizer, mul_inv_cancel]
  have hcP : n * (permPoint R w)⁻¹ ∈ P := by
    apply Dynamic.centralizer_le_parabolic (CommGroupScheme.groupHom ν ≫ i)
    rw [dynamicCentralizer_diagonalTorus_of_isGeneric k ν hν]
    exact centralizerPoints_le_torusCentralizer i hc
  have upper {x} (hx : x ∈ P) (a b : Fin N) (hab : b < a) : e x a b = 0 := by
    change x ∈ (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i)).carrier _ at hx
    rw [cocharacterOfWeights_comp_diagonalTorus, parabolic_diagonalCocharacter] at hx
    have h := (Langlands.GeneralLinear.mem_upperTriangularSubgroup_iff _).mp
      (pointsEquiv_mem_upperTriangularSubgroup hweight hx) a b hab
    change globalSectionsEquiv R (pointsEquiv (Fin N) R _ x a b) = 0
    rw [h, map_zero]
  have hperm : e (permPoint R w) = Langlands.GeneralLinear.permutation N k w := by
    have hm : e (permPoint R w) = permGL k w := by
      change glRingEquiv (globalSectionsEquiv R) (pointsEquiv (Fin N) R _ (permPoint R w)) = _
      simp only [permPoint, MulEquiv.apply_symm_apply, glRingEquiv_eq_map, map_permGL]
      rfl
    rw [hm]
    apply Units.ext
    ext a b
    change permMatrix k w a b = Langlands.GeneralLinear.permutation N k w a b
    rw [Langlands.GeneralLinear.permutation_entry, permMatrix, Matrix.of_apply]
    exact if_congr eq_comm rfl rfl
  let p' := p * (n * (permPoint R w)⁻¹)
  refine ⟨e p', e q, w, upper (P.mul_mem hp hcP), upper hq, ?_⟩
  calc
    g = e (p * n * q) := by rw [← hg, e.apply_symm_apply]
    _ = e (p' * permPoint R w * q) := by
      congr 1
      simp only [p', mul_assoc, inv_mul_cancel_left]
    _ = _ := by simp only [map_mul, hperm]

end Langlands.BruhatTits.Bruhat
