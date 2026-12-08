import Langlands.GroupScheme.MatrixRepresentation.NormalCharacterSpan
import Langlands.GroupScheme.AffineGmAttractingScheme
import Langlands.GroupScheme.Dynamic.CocharacterWeightCriterion
import Langlands.GroupScheme.Dynamic.Representability
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The dynamic parabolic preserves the Laurent order of a vector -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Pointwise

namespace Langlands.GroupScheme.MatrixRepresentation

open GmCoordinateAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 80000

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "C" => CommAlgCat.of (CommRingCat.of k) k
local notation "L" => laurentAlgebra C
local notation "P" => polynomialAlgebra C
set_option quotPrecheck false in
local notation "𝕋" => (algSpec (CommRingCat.of k)).obj (op L)

/-- The orbit vector on the actual Laurent test for a cocharacter. -/
def cocharacterOrbitVector (ρ : MatrixRepresentation G n)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (v : n → k) :
    n → LaurentPolynomial k :=
  ρ.affineAction L (Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom)
    (fun i => LaurentPolynomial.C (v i))

private theorem coeff_toLaurent_mul_eq_zero_below (p : Polynomial k) (v : LaurentPolynomial k)
    {m j : ℤ} (hv : ∀ d < m, v.coeff d = 0) (hj : j < m) :
    (Polynomial.toLaurent p * v).coeff j = 0 := by
  by_contra hn
  obtain ⟨a, ha, b, hb, h⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hn))
  have ha' : 0 ≤ a := le_of_not_gt fun hneg =>
    (Finsupp.mem_support_iff.mp ha) (AffineLine.coeff_toLaurent_of_neg p hneg)
  have hb' : m ≤ b := le_of_not_gt fun hlt => (Finsupp.mem_support_iff.mp hb) (hv b hlt)
  omega

omit [DecidableEq n] in
private theorem coeff_mulVec_map_toLaurent (B : Matrix n n (Polynomial k))
    (v : n → LaurentPolynomial k) {m : ℤ} (hv : ∀ i j, j < m → (v i).coeff j = 0) :
    ∀ i j, j < m → ((B.map Polynomial.toLaurent *ᵥ v) i).coeff j = 0 := by
  intro i j hj
  rw [Matrix.mulVec, dotProduct, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a _ => coeff_toLaurent_mul_eq_zero_below (B i a) _ (hv a) hj

omit [DecidableEq n] in
private theorem coeff_mulVec_map_C (B : Matrix n n k)
    (v : n → LaurentPolynomial k) {m : ℤ} (hv : ∀ i j, j < m → (v i).coeff j = 0) :
    ∀ i j, j < m → ((B.map LaurentPolynomial.C *ᵥ v) i).coeff j = 0 := by
  have h : (B.map Polynomial.C).map Polynomial.toLaurent = B.map LaurentPolynomial.C := by
    apply Matrix.ext
    intro i j
    exact Polynomial.toLaurent_C _
  rw [← h]
  exact coeff_mulVec_map_toLaurent _ _ hv

/-- Invertible constant coordinate changes preserve Laurent order bounds. -/
theorem coeff_mulVec_map_C_iff (B : GL n k) (v : n → LaurentPolynomial k) (m : ℤ) :
    (∀ i j, j < m → (v i).coeff j = 0) ↔
      ∀ i j, j < m → ((((B : Matrix n n k).map LaurentPolynomial.C) *ᵥ v) i).coeff j = 0 := by
  refine ⟨coeff_mulVec_map_C _ v, fun h => ?_⟩
  let U := Matrix.GeneralLinearGroup.map LaurentPolynomial.C B
  have he : (↑U⁻¹ : Matrix n n (LaurentPolynomial k)) *ᵥ (↑U *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  have hh := coeff_mulVec_map_C (↑B⁻¹ : Matrix n n k) _ h
  change ∀ i j, j < m → (((↑U⁻¹ : Matrix n n (LaurentPolynomial k)) *ᵥ (↑U *ᵥ v)) i).coeff j = 0 at hh
  rwa [he] at hh

private theorem exists_polynomial_point_of_parabolic
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (hp : p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _))) :
    ∃ x : G.affinePoints P,
      (algSpec (CommRingCat.of k)).map (polynomialInclusion C).op ≫ x =
        (Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom) *
          G.constantPoint p 𝕋 *
            (Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom)⁻¹ := by
  let T := (algSpec (CommRingCat.of k)).obj (op C)
  let p₀ := G.constantPoint p T
  have hp₀ : p₀ ∈ (Dynamic.parabolic χ).carrier T := by
    let b : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
      Over.homMk T.hom (Category.comp_id _)
    exact (Dynamic.parabolic χ).comp_mem b hp
  obtain ⟨e, he⟩ := (Dynamic.mem_parabolic χ).mp hp₀
  let x := (polynomialSchemeIso C).hom ≫ AffineLine.polynomialPoint (affineTestMap C) ≫ e
  let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom
  refine ⟨x, ?_⟩
  change (algSpec (CommRingCat.of k)).map (polynomialInclusion C).op ≫ x =
    t * G.constantPoint p 𝕋 * t⁻¹
  have hcomp := AffineLine.laurentInclusion_comp_of_whiskerLeft (affineTestMap C) he
  dsimp only [x]
  rw [← Category.assoc, ← laurentSchemeIso_comp_inclusion, Category.assoc, hcomp]
  simp only [Dynamic.orbit, MonObj.comp_mul, GrpObj.comp_inv]
  have ht : (laurentSchemeIso C).hom ≫
      (AffineLine.laurentPoint (affineTestMap C) ≫
        snd T (Gm (Spec (CommRingCat.of k))).X ≫ χ.hom.hom) = t := by
    dsimp only [t, Dynamic.CocharacterWeights.laurentGmPoint]
    rfl
  have hconst : (laurentSchemeIso C).hom ≫
      (AffineLine.laurentPoint (affineTestMap C) ≫
        fst T (Gm (Spec (CommRingCat.of k))).X ≫ p₀) =
      G.constantPoint p 𝕋 := by
    have hfst : (laurentSchemeIso C).hom ≫ AffineLine.laurentPoint (affineTestMap C) ≫
        fst T (Gm (Spec (CommRingCat.of k))).X =
        (algSpec (CommRingCat.of k)).map (GmCoordinateAction.constant C).op :=
      laurentSchemeIso_comp_fst C
    calc
      _ = ((laurentSchemeIso C).hom ≫ AffineLine.laurentPoint (affineTestMap C) ≫
          fst T (Gm (Spec (CommRingCat.of k))).X) ≫ p₀ := by simp only [Category.assoc]
      _ = _ := by rw [hfst]; exact G.constantPoint_naturality p _
  rw [ht, hconst]

private theorem exists_polynomial_matrix_of_parabolic
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (hp : p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _))) :
    ∃ B : Matrix n n (Polynomial k),
      B.map Polynomial.toLaurent =
        (ρ.affineMatrix L
          ((Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom) *
            G.constantPoint p 𝕋 *
              (Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom)⁻¹) :
          Matrix n n (LaurentPolynomial k)) := by
  obtain ⟨x, hx⟩ := exists_polynomial_point_of_parabolic χ p hp
  have hm := ρ.affineMatrix_naturality (polynomialInclusion C) x
  rw [hx] at hm
  refine ⟨ρ.affineMatrix P x, ?_⟩
  exact (congrArg (fun U : GL n (LaurentPolynomial k) => (U : Matrix n n (LaurentPolynomial k)))
    hm).symm

private theorem affineAction_constantPoint_eq_mulVec
    (ρ : MatrixRepresentation G n) (p : rationalPoints G) (v : n → k) :
    ρ.affineAction L (G.constantPoint p 𝕋) (fun i => LaurentPolynomial.C (v i)) =
      fun i => LaurentPolynomial.C (((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) i) := by
  rw [affineAction_apply, affineMatrix_constantPoint]
  funext i
  exact ((LaurentPolynomial.C : k →+* LaurentPolynomial k).map_mulVec _ _ i).symm

private theorem coeff_cocharacterOrbitVector_parabolic_of_lt
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (hp : p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)))
    (v : n → k) (m : ℤ)
    (hv : ∀ i j, j < m → (ρ.cocharacterOrbitVector χ v i).coeff j = 0) :
    ∀ i j, j < m →
      (ρ.cocharacterOrbitVector χ ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) i).coeff j = 0 := by
  obtain ⟨B, hB⟩ := exists_polynomial_matrix_of_parabolic ρ χ p hp
  let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom
  let c := G.constantPoint p 𝕋
  let v' : n → LaurentPolynomial k := fun i => LaurentPolynomial.C (v i)
  have hprod :
      ρ.affineAction L (t * c * t⁻¹) (ρ.affineAction L t v') =
        ρ.affineAction L t (ρ.affineAction L c v') := by
    rw [← LinearEquiv.mul_apply, ← map_mul, ← LinearEquiv.mul_apply, ← map_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [affineAction_constantPoint_eq_mulVec ρ p v, affineAction_apply] at hprod
  have hvec : B.map Polynomial.toLaurent *ᵥ ρ.cocharacterOrbitVector χ v =
      ρ.cocharacterOrbitVector χ ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) := by
    rw [hB]
    exact hprod
  rw [← hvec]
  exact coeff_mulVec_map_toLaurent B _ hv

/-- Moving the vector by a rational point of the dynamic parabolic preserves
every lower bound on the exponents in its cocharacter orbit. -/
theorem cocharacterOrbitVector_order_iff_parabolic
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (hp : p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)))
    (v : n → k) (m : ℤ) :
    (∀ i j, j < m → (ρ.cocharacterOrbitVector χ v i).coeff j = 0) ↔
      ∀ i j, j < m →
        (ρ.cocharacterOrbitVector χ ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) i).coeff j = 0 := by
  refine ⟨coeff_cocharacterOrbitVector_parabolic_of_lt ρ χ p hp v m, fun h => ?_⟩
  have hv := coeff_cocharacterOrbitVector_parabolic_of_lt ρ χ p⁻¹
    (Subgroup.inv_mem _ hp) ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) m h
  rwa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec] at hv

private theorem cocharacterOrbitVector_conjugation
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (v : n → k) :
    ρ.cocharacterOrbitVector (χ ≫ (G.innerIso p).hom) ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) =
      (ρ.rationalMatrix p : Matrix n n k).map LaurentPolynomial.C *ᵥ
        ρ.cocharacterOrbitVector χ v := by
  let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom
  let t' := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫
    (χ ≫ (G.innerIso p).hom).hom.hom
  let c := G.constantPoint p 𝕋
  let v' : n → LaurentPolynomial k := fun i => LaurentPolynomial.C (v i)
  have h : t' * c = c * t := by
    dsimp only [t']
    rw [Grp.comp_hom_hom, ← Category.assoc, G.comp_innerIso_hom]
    simp only [c, t, mul_assoc, inv_mul_cancel, mul_one]
  have hact : ρ.affineAction L t' (ρ.affineAction L c v') =
      ρ.affineAction L c (ρ.affineAction L t v') := by
    rw [← LinearEquiv.mul_apply, ← map_mul, ← LinearEquiv.mul_apply, ← map_mul, h]
  rw [affineAction_constantPoint_eq_mulVec ρ p v, affineAction_apply ρ L c,
    affineMatrix_constantPoint] at hact
  exact hact

private theorem coeff_cocharacterOrbitVector_conjugate_of_lt
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (v : n → k) (m : ℤ)
    (hv : ∀ i j, j < m → (ρ.cocharacterOrbitVector χ v i).coeff j = 0) :
    ∀ i j, j < m → (ρ.cocharacterOrbitVector (χ ≫ (G.innerIso p).hom)
      ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) i).coeff j = 0 := by
  rw [cocharacterOrbitVector_conjugation]
  exact coeff_mulVec_map_C _ _ hv

/-- Simultaneous conjugation of the cocharacter and translation of the
vector preserve every lower bound on the Laurent exponents. -/
theorem cocharacterOrbitVector_order_iff_conjugation
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : rationalPoints G) (v : n → k) (m : ℤ) :
    (∀ i j, j < m → (ρ.cocharacterOrbitVector χ v i).coeff j = 0) ↔
      ∀ i j, j < m → (ρ.cocharacterOrbitVector (χ ≫ (G.innerIso p).hom)
        ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) i).coeff j = 0 := by
  refine ⟨coeff_cocharacterOrbitVector_conjugate_of_lt ρ χ p v m, fun h => ?_⟩
  have hv := coeff_cocharacterOrbitVector_conjugate_of_lt ρ (χ ≫ (G.innerIso p).hom) p⁻¹
    ((ρ.rationalMatrix p : Matrix n n k) *ᵥ v) m h
  rwa [Category.assoc, innerIso_inv_hom, Iso.hom_inv_id, Category.comp_id,
    Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec] at hv

end Langlands.GroupScheme.MatrixRepresentation
