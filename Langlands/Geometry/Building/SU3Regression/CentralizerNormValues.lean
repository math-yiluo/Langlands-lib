import Langlands.GroupScheme.Examples.HermitianRootCentralizerCharacter
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.Geometry.Building.CentralizerNormValuation
import Langlands.Geometry.Building.KPCentralizerCompatibility
import Langlands.GroupScheme.Examples.SU3RootHeisenbergComparison
import Mathlib.RingTheory.Norm.Transitivity

/-! # Norm values of a character of the centralizer of the split torus of `SU_3` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root
open Langlands.Geometry.Building

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

local notation "σ" => conjugation k L

/-- The norm of a separable quadratic extension is the product with the conjugate. -/
theorem algebraMap_norm_eq_mul_conjugation (x : L) :
    algebraMap k L (Algebra.norm k x) = x * σ x := by
  classical
  have : FiniteDimensional k L :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two k L]; decide)
  rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ k L]
  simp [Ne.symm (conjugation_ne_one k L)]

/-- If `σ(x) = x` or `σ(x) x = 1`, the norm of `x` is a square in `k`. -/
theorem exists_norm_eq_sq_of_conj (x : Lˣ)
    (hx : σ (x : L) = x ∨ σ (x : L) * x = 1) :
    ∃ c : kˣ, Units.map (Algebra.norm k : L →* k) x = c ^ 2 := by
  rcases hx with h | h
  · obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_conjugation_eq k L (x := (x : L)) h
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact x.ne_zero hc.symm
    refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, Units.val_mk0]
    change Algebra.norm k (x : L) = c ^ 2
    rw [← hc, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two k L]
  · refine ⟨1, Units.ext ?_⟩
    simp only [Units.coe_map, one_pow, Units.val_one]
    apply (algebraMap k L).injective
    change algebraMap k L (Algebra.norm k (x : L)) = algebraMap k L 1
    rw [algebraMap_norm_eq_mul_conjugation, mul_comm, h, map_one]

variable {H : DiagonalForm (fieldInvolution k L) Unit}
  {w : Unit → Lˣ} {hw : ∀ i, (w i : L) = H.weight i}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ groupScheme k L H w hw}
  (Z : CentralizerDatum i) (g : rationalPoints (groupScheme k L H w hw))
  (e : S.toGrp ≅ (Gm (Spec (CommRingCat.of k))).toGrp)
  (he : i ≫ ((groupScheme k L H w hw).innerIso g).hom = e.hom ≫ cocharacter k L H w hw)

include he in
/-- Conjugation by `g` carries the centralizer `Z` of `S` onto a representative of the
centralizer of the split diagonal cocharacter. -/
theorem isRepresentedBy_conj :
    (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy
      (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) :=
  Z.isRepresentedBy.torusCentralizer_of_iso_square e _ he

include he in
theorem comp_conj_eq :
    Z.s ≫ Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom =
      e.hom ≫ cocharacter k L H w hw := by
  rw [← Category.assoc, Z.comp_eq, he]

/-- The character of `Z_L` obtained from the last diagonal entry after conjugation by `g`. -/
abbrev conjCharacter : rationalCharacters (GaloisPointComparison.baseChanged k L Z.Z) :=
  centralizerCharacter (isRepresentedBy_conj Z g e he)

/-- The character `-e` of `S`: the character `s ↦ (e.hom s)⁻¹`, obtained by composing `e.hom`
with inversion on `G_m`. -/
abbrev conjRoot : characterLattice S :=
  rationalCharacters.equivCharacterLattice S (-(Additive.ofMul e.hom : rationalCharacters S.toGrp))

/-- The restriction of `conjCharacter` to `S_L` is the base change of `conjRoot`. -/
theorem characterRestrict_conjCharacter :
    characterRestrict ((GroupScheme.baseChange (GaloisPointComparison.baseMap k L)).map Z.s)
        (conjCharacter Z g e he) =
      rationalCharacters.baseChange (GaloisPointComparison.baseMap k L)
        ((rationalCharacters.equivCharacterLattice S).symm (conjRoot e)) := by
  rw [AddEquiv.symm_apply_apply]
  exact characterRestrict_centralizerCharacter _ Z.s e.hom (comp_conj_eq Z g e he)

/-- Conjugation by `g` on rational points. -/
theorem map_conj (z : rationalPoints Z.Z) :
    rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z =
      g * rationalPoints.map Z.j z * g⁻¹ := by
  rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    constantPoint_self]
  rfl

/-- The value of `conjCharacter` at the scalar extension of `z` is the last diagonal entry of the
matrix of `g z g⁻¹`. -/
theorem conjCharacter_eval (z : rationalPoints Z.Z) :
    (rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z z) : L) =
      rationalMatrix k L H w hw (g * rationalPoints.map Z.j z * g⁻¹)
        (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := by
  rw [← map_conj, rationalMatrix_map_last]

/-- **Norms at points conjugate into their inverse.** If `z n z = n` in `G(k)` for some rational
point `n`, then the norm of the value of `conjCharacter` at `z_L` is a square. -/
theorem exists_norm_conjCharacter_eq_sq (z : rationalPoints Z.Z)
    (n : rationalPoints (groupScheme k L H w hw))
    (h : rationalPoints.map Z.j z * n * rationalPoints.map Z.j z = n) :
    ∃ c : kˣ, Units.map (Algebra.norm k : L →* k)
      (rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z z)) = c ^ 2 := by
  have hj := isRepresentedBy_conj Z g e he
  set P := rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z with hPdef
  have hP := rationalMatrix_map_eq_diagonal hj z
  have hPN : P * (g * n * g⁻¹) * P = g * n * g⁻¹ := by
    rw [hPdef, map_conj]
    calc g * rationalPoints.map Z.j z * g⁻¹ * (g * n * g⁻¹) *
          (g * rationalPoints.map Z.j z * g⁻¹) =
        g * (rationalPoints.map Z.j z * n * rationalPoints.map Z.j z) * g⁻¹ := by group
      _ = g * n * g⁻¹ := by rw [h]
  obtain ⟨a, ha⟩ := exists_mul_last_eq_one hP hPN
  have hform : PreservesForm H
      (Matrix.diagonal fun b => rationalMatrix k L H w hw P b b) := by
    rw [← hP]
    exact (rationalMatrixEquiv k L H w hw P).2.1
  have hconj := last_conj_of_mul_last_eq_one (weight_ne_zero hw) hform a ha
  apply exists_norm_eq_sq_of_conj
  have hval : (rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) : L) =
        rationalMatrix k L H w hw P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) :=
    (rationalMatrix_map_last hj z).symm
  rw [hval]
  exact hconj

/-- **Every unit is a value.** For every `y ∈ L^×` some rational point `z` of `Z` has
`conjCharacter` value `y` at `z_L`: the conjugate by `g⁻¹` of the torus point
`diag(σ(y)⁻¹, σ(y) y⁻¹, y)`. -/
theorem exists_conjCharacter_eval_eq (y : Lˣ) :
    ∃ z : rationalPoints Z.Z, rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) = y := by
  have hj := isRepresentedBy_conj Z g e he
  let z := (hj.pointsEquiv (Over.mk (𝟙 _))).symm
    ⟨torusPoint k L H w hw y, torusPoint_mem_torusCentralizer y⟩
  have hz : rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z =
      torusPoint k L H w hw y :=
    hj.pointsEquiv_symm_comp _
  refine ⟨z, Units.ext ?_⟩
  rw [← rationalMatrix_map_last hj z, hz, rationalMatrix_torusPoint, Matrix.diagonal_apply_eq]
  rfl

end Langlands.GroupScheme.HermitianRoot.SchemeModel
