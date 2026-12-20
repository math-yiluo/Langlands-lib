import Langlands.Endoscopy.LocalDuality.TorusDuality
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # The fixed dual point −1 of a quadratic norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois Langlands.Algebra.SeparableTensor
open scoped _root_.CategoryTheory.MonObj Classical

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2)

private theorem splitPoly (x : E) : ((minpoly F x).map (algebraMap F K)).Splits := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  exact WeilGm.separable_minpoly_splits F E K x

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "coord" => WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K
  (splitPoly F E K)

include h₂ in
private lemma card_embeddings : Fintype.card (E →ₐ[F] K) = 2 :=
  (WeilGm.separableEmbedding_card F E K (splitPoly F E K)).trans h₂

include h₂ in
private lemma pair_univ {τ υ : E →ₐ[F] K} (h : υ ≠ τ) :
    ({υ, τ} : Finset (E →ₐ[F] K)) = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp [h, card_embeddings F E K h₂])

include h₂ in
private lemma neg_coordinate {τ υ : E →ₐ[F] K} (h : υ ≠ τ) (x : Y) :
    (coord x).val υ = -(coord x).val τ := by
  have hz : (∑ j, (coord x).val j) = 0 := (coord x).property
  rw [← pair_univ F E K h₂ h, Finset.sum_pair h] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- A choice of embedding of the quadratic field gives a coordinate on the
geometric cocharacter lattice of its norm-one torus. -/
def quadraticCoordinate (h : Module.finrank F E = 2) (τ : E →ₐ[F] K) : Y ≃+ ℤ :=
  let p : Y →+ ℤ := {
    toFun x := (coord x).val τ
    map_zero' := by rw [AddEquiv.map_zero]; rfl
    map_add' x y := by rw [AddEquiv.map_add]; rfl }
  AddEquiv.ofBijective p (by
    constructor
    · intro x y hxy
      change (coord x).val τ = (coord y).val τ at hxy
      apply (coord).injective
      apply Subtype.ext
      funext υ
      by_cases hυ : υ = τ
      · exact hυ.symm ▸ hxy
      · rw [neg_coordinate F E K h hυ, neg_coordinate F E K h hυ y, hxy]
    · intro n
      have : Nontrivial (E →ₐ[F] K) := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [card_embeddings F E K h]; decide)
      obtain ⟨υ, hυ⟩ := exists_ne τ
      let m : (WeilGm.embeddingCoordinateSum F E K).ker :=
        ⟨fun j => if j = τ then n else -n, by
          change (∑ j, if j = τ then n else -n) = 0
          rw [← pair_univ F E K h hυ, Finset.sum_pair hυ]
          simp [hυ]⟩
      refine ⟨(coord).symm m, ?_⟩
      change (coord ((coord).symm m)).val τ = n
      rw [AddEquiv.apply_symm_apply]
      simp [m])

theorem quadraticCoordinate_apply (τ : E →ₐ[F] K) (x : Y) :
    quadraticCoordinate F E K h₂ τ x = (coord x).val τ := rfl

theorem quadraticCoordinate_action (τ : E →ₐ[F] K) (σ : K ≃ₐ[F] K) (x : Y) :
    quadraticCoordinate F E K h₂ τ (torusAction F K T σ x) =
      quadraticCoordinate F E K h₂ (σ.symm.toAlgHom.comp τ) x :=
  congrFun (WeilGm.normOneSeparableEmbeddingCocharacterEquiv_galoisRepresentation F E K
    (splitPoly F E K) σ x) τ

/-- In either embedding coordinate the dual point `−1` takes the same value. -/
theorem quadraticCoordinate_sign (τ υ : E →ₐ[F] K) (x : Y) :
    (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ υ x =
      (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ x := by
  by_cases h : υ = τ
  · rw [h]
  rw [quadraticCoordinate_apply, quadraticCoordinate_apply, neg_coordinate F E K h₂ h,
    zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The nonidentity fixed dual point in a geometric cocharacter chart. -/
def quadraticKappa (h : Module.finrank F E = 2) (τ : E →ₐ[F] K) :
    fixedDual (torusAction F K T) :=
  ⟨(zpowersHom ℂˣ (-1)).comp (quadraticCoordinate F E K h τ).toAddMonoidHom.toMultiplicative,
    fun σ x => by
      change (-1 : ℂˣ) ^ quadraticCoordinate F E K h τ (torusAction F K T σ x) =
        (-1 : ℂˣ) ^ quadraticCoordinate F E K h τ x
      rw [quadraticCoordinate_action, quadraticCoordinate_sign F E K h τ]⟩

theorem quadraticKappa_apply (τ : E →ₐ[F] K) (x : Y) :
    (quadraticKappa F E K h₂ τ).val (ofAdd x) =
      (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ x := rfl

theorem quadraticKappa_independent (τ υ : E →ₐ[F] K) :
    quadraticKappa F E K h₂ τ = quadraticKappa F E K h₂ υ :=
  Subtype.ext (MonoidHom.ext fun x => quadraticCoordinate_sign F E K h₂ υ τ x.toAdd)

theorem quadraticKappa_ne_one (τ : E →ₐ[F] K) : quadraticKappa F E K h₂ τ ≠ 1 := by
  intro h
  let e := quadraticCoordinate F E K h₂ τ
  have ha := quadraticKappa_apply F E K h₂ τ (e.symm 1)
  change (quadraticKappa F E K h₂ τ).val _ = (-1 : ℂˣ) ^ e (e.symm 1) at ha
  rw [h, AddEquiv.apply_symm_apply, zpow_one] at ha
  have : (1 : ℂ) = -1 := congrArg Units.val ha
  norm_num at this

include h₂ in
/-- A Galois element interchanging the two embeddings acts by negation. -/
theorem quadraticCoordinate_exists_negation (τ : E →ₐ[F] K) :
    ∃ σ, ∀ x : Y, torusAction F K T σ x = -x := by
  have : Nontrivial (E →ₐ[F] K) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_embeddings F E K h₂]; decide)
  obtain ⟨υ, hυ⟩ := exists_ne τ
  let : Algebra E K := τ.toRingHom.toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  let s := AlgEquiv.ofBijective (υ.liftNormal K) (AlgHom.normal_bijective F K K _)
  have hs : s.toAlgHom.comp τ = υ := by
    ext a
    exact υ.liftNormal_commutes K a
  refine ⟨s.symm, fun x => (quadraticCoordinate F E K h₂ τ).injective ?_⟩
  rw [quadraticCoordinate_action, AlgEquiv.symm_symm, hs, AddEquiv.map_neg]
  exact neg_coordinate F E K h₂ hυ x

/-- The fixed dual points are precisely the two signs. -/
theorem quadraticKappa_cases (τ : E →ₐ[F] K) (ξ : fixedDual (torusAction F K T)) :
    ξ = 1 ∨ ξ = quadraticKappa F E K h₂ τ := by
  let e := quadraticCoordinate F E K h₂ τ
  let x := e.symm 1
  have hx : e x = 1 := e.apply_symm_apply _
  obtain ⟨σ, hσ⟩ := quadraticCoordinate_exists_negation F E K h₂ τ
  have hi := ξ.property σ x
  rw [hσ, ofAdd_neg, map_inv] at hi
  have hsq : ξ.val (ofAdd x) ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (fun a => a * ξ.val (ofAdd x)) hi.symm).trans (inv_mul_cancel _)
  have hval : (ξ.val (ofAdd x) : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  have formula (y : Y) : ξ.val (ofAdd y) = ξ.val (ofAdd x) ^ e y := by
    rw [← map_zpow, ← ofAdd_zsmul]
    have hy : e y • x = y := e.injective (by
      change e.toAddMonoidHom (e y • x) = e y
      rw [map_zsmul e.toAddMonoidHom]
      change e y • e x = e y
      rw [hx, smul_eq_mul, mul_one])
    rw [hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval with h | h
  · left
    have hx' : ξ.val (ofAdd x) = 1 := Units.ext h
    refine Subtype.ext (MonoidHom.ext fun y => ?_)
    exact (formula y.toAdd).trans (by rw [hx', one_zpow]; rfl)
  · right
    have hx' : ξ.val (ofAdd x) = -1 := Units.ext h
    refine Subtype.ext (MonoidHom.ext fun y => ?_)
    exact (formula y.toAdd).trans (by rw [hx']; rfl)

end Langlands.Endoscopy.LocalDuality
