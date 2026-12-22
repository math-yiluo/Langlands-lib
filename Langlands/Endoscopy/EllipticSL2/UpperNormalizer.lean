import Langlands.Endoscopy.EllipticSL2.CorootCoordinates
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.HomConjugacy

/-! # Detecting the upper pinning normalizer on points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {K : Type} [Field K] [CharZero K]

/-- Commuting with the coroot at `2` already forces a matrix into the diagonal torus. -/
theorem diagonal_of_commute_two (g : SL(2, K))
    (hg : Commute g (diag2 (2 : K) (by norm_num))) :
    ∃ v : Kˣ, g = diag2 v.val v.ne_zero := by
  have h := congrArg Subtype.val hg.eq
  rw [coe_mul, coe_mul, diag2_coe'] at h
  have h₁ := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 1) h
  have h₂ := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 1 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  have h₃ : g.val 0 1 = 0 := by linear_combination -2 / 3 * h₁
  have h₄ : g.val 1 0 = 0 := by linear_combination 2 / 3 * h₂
  have hdet := g.property
  rw [Matrix.det_fin_two, h₃, zero_mul, sub_zero] at hdet
  let v : Kˣ := ⟨g.val 0 0, g.val 1 1, hdet, (mul_comm _ _).trans hdet⟩
  refine ⟨v, Subtype.ext ?_⟩
  rw [diag2_coe', ← Units.val_inv_eq_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v, h₃, h₄]

omit [CharZero K] in
theorem tits_inverts_diagonal (t : K) (ht : t ≠ 0) (v : Kˣ) :
    tits t ht * diag2 v.val v.ne_zero * (tits t ht)⁻¹ = (diag2 v.val v.ne_zero)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tits] <;> field_simp

local notation "Y" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

section Normalizer

variable {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G)
  (M : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) →* SL(2, K))

omit [IsAffineHom G.X.hom] in
/-- A torus containing the coroot at `2` has diagonal image. -/
theorem torus_diagonal_of_contains_two
    (z : Y ⟶ T.toGrp.X) (hz : M (z ≫ i.hom.hom) = diag2 (2 : K) (by norm_num))
    (x : Y ⟶ T.toGrp.X) : ∃ v : Kˣ, M (x ≫ i.hom.hom) = diag2 v.val v.ne_zero := by
  apply diagonal_of_commute_two
  rw [← hz]
  apply Commute.map
  change (x ≫ i.hom.hom) * (z ≫ i.hom.hom) = (z ≫ i.hom.hom) * (x ≫ i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm x z]

/-- A faithful point representation detects the scheme normalizer of a split torus.
The element with the Tits matrix induces inversion. -/
theorem normalizer_of_tits (hs : IsSplitTorus T.toGrp) (hi : Function.Injective M)
    (z : Y ⟶ T.toGrp.X) (hz : M (z ≫ i.hom.hom) = diag2 (2 : K) (by norm_num))
    (n : Y ⟶ G.X) (t : K) (ht : t ≠ 0) (hn : M n = tits t ht) :
    ∃ w : T ≅ T, w.hom = -𝟙 T ∧ IsNormalizingPoint i n w := by
  have h : (-𝟙 T) ≫ (-𝟙 T) = 𝟙 T := by rw [Preadditive.neg_comp_neg, Category.comp_id]
  let w : T ≅ T := ⟨-𝟙 T, -𝟙 T, h, h⟩
  refine ⟨w, rfl, ?_⟩
  apply Grp.hom_ext
  apply hs.hom_ext_kpoints
  intro x
  have hw : x ≫ (CommGroupScheme.groupHom w.hom).hom.hom = x⁻¹ := by
    change x ≫ (CommGroupScheme.groupHom (-𝟙 T)).hom.hom = x⁻¹
    rw [← neg_one_zsmul, comp_groupHom_zsmul, zpow_neg_one]
    congr 1
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [comp_innerIso_hom, constantPoint_self, hw, GrpObj.inv_comp]
  apply hi
  obtain ⟨v, hv⟩ := torus_diagonal_of_contains_two i M z hz x
  rw [map_mul, map_mul, map_inv, map_inv, hn, hv, tits_inverts_diagonal]

end Normalizer

section Coordinates

variable {F : Type} [Field F] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (pin : GaloisPinningData F K G) (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))
  (t : Fˣ) (a : pin.toSplitPinning.base.support)

local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G
local notation "tK" => algebraMap F K t
local notation "bc" => algebraBaseMap F K

/-- The three matrix coordinates for the upper pinning. -/
structure UpperRootCoordinates where
  diagonal : ∀ v : Kˣ, M (b (pinnedCorootPoint pin a.val v ≫ (p).inclusion.hom.hom)) =
    diag2 (v : K) v.ne_zero
  x : AdditiveGroup K ⟶ (GroupScheme.baseChange bc).obj G
  y : AdditiveGroup K ⟶ (GroupScheme.baseChange bc).obj G
  normalized : IsNormalizedRootHom (p).inclusion ((p).rootDatum.root a)
    (pinnedRootVector (p) a) x
  opposite : VectorGroup.IsTorusEquivariant (p).inclusion y (-(p).rootDatum.root a)
  upper : (M (b (rootPoint x 1))).val = !![1, tK; 0, 1]
  lower : (M (b (rootPoint y (-1)))).val = !![1, 0; -(tK)⁻¹, 1]

variable {pin M t a}

theorem UpperRootCoordinates.hasUpperRootMaps
    (r : UpperRootCoordinates pin M t a) (hi : Function.Injective M) :
    HasUpperRootMaps pin M t a := by
  refine ⟨r.diagonal, r.x, r.y, r.normalized, r.opposite, r.upper, r.lower, ?_⟩
  let n := rootPoint r.x 1 * rootPoint r.y (-1) * rootPoint r.x 1
  have ht : (tK) ≠ 0 := (Units.map (algebraMap F K).toMonoidHom t).ne_zero
  have hn : M (b n) = tits (tK) ht := by
    apply Subtype.ext
    simp only [n, map_mul, coe_mul, r.upper, r.lower, tits_val]
  obtain ⟨w, _, hw⟩ := normalizer_of_tits (p).inclusion (M.comp (b).toMonoidHom)
    (p).isSplitTorus (hi.comp (b).injective) _
    (r.diagonal (Units.mk0 2 (by norm_num))) n (tK) ht hn
  exact ⟨w, hw⟩

end Coordinates

end Langlands.Endoscopy.EllipticSL2
