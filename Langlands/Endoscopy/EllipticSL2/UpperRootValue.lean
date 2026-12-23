import Langlands.Endoscopy.EllipticSL2.UpperNormalizer
import Langlands.Endoscopy.TransferFactor.RootMapRigidity
import Langlands.GroupScheme.Reductive.LocalRootGroupParam

/-! # Upper root values and coefficient conjugation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (pin : GaloisPinningData F K G)

local notation "Y" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G
local notation "bc" => algebraBaseMap F K

theorem pinnedCorootPoint_eq (j : pin.rootIndex) (v : Kˣ) :
    pinnedCorootPoint pin j v =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm v ≫
        (CommGroupScheme.groupHom ((p).rootDatum.coroot j)).hom.hom := by
  let e := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K
  let z := (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm v
  have hz : Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K))) (e.inv ≫ z) = v := by
    refine Eq.trans ?_ ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).apply_symm_apply v)
    apply Units.ext
    rw [Gm.affinePointsEquiv_val, Gm.pointsEquiv_naturality]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K)))
        (Gm.pointsEquiv _ (Langlands.AlgebraicGeometry.PointTopology.ringTest K K) z).val) = _
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
    rfl
  rw [pinnedCorootPoint, ← Category.assoc, (MulEquiv.eq_symm_apply _).mpr hz]

theorem charValue_pinnedCorootPoint (j : pin.rootIndex) (v : Kˣ) :
    VectorGroup.charValue ((p).rootDatum.root j) Y (pinnedCorootPoint pin j v) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ((v : K) ^ 2) := by
  let z := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm v
  have hpair : gmEndEquiv K ((p).rootDatum.coroot j ≫ (p).rootDatum.root j) = 2 := by
    rw [← latticePairing_apply, ← (p).isRootDatum.1,
      RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
  have he : z ≫ (CommGroupScheme.groupHom
      ((p).rootDatum.coroot j ≫ (p).rootDatum.root j)).hom.hom = z ^ (2 : ℕ) := by
    rw [eq_gmEndEquiv_zsmul K ((p).rootDatum.coroot j ≫ (p).rootDatum.root j),
      hpair, Gm.comp_zsmul_id]
    norm_num
  apply (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  rw [pinnedCorootPoint_eq, VectorGroup.charValue, Category.assoc]
  change (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K))) (z ≫
    (CommGroupScheme.groupHom ((p).rootDatum.coroot j ≫ (p).rootDatum.root j)).hom.hom) : K) =
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((v : K) ^ 2))
  rw [he, map_pow]
  simp [z]

variable {pin} {M : affinePoints G (CommAlgCat.of F K) →* SL(2, K)}
  {t : Fˣ} {a : pin.toSplitPinning.base.support}
  (r : UpperRootCoordinates pin M t a)

include r

/-- The simple coroot acts on the parameter by squaring. -/
theorem UpperRootCoordinates.upper_sq (v : Kˣ) :
    (M (b (rootPoint r.x ((v : K) ^ 2)))).val =
      !![1, (v : K) ^ 2 * algebraMap F K t; 0, 1] := by
  have h := r.normalized.1 (Y) (pinnedCorootPoint pin a.val v)
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv 1)
  rw [charValue_pinnedCorootPoint, map_one, mul_one] at h
  have h1 : VectorGroup.scalarPoint (CommRingCat.of K) (Y) 1 ≫ r.x.hom.hom =
      rootPoint r.x 1 := by rw [rootPoint, map_one]
  rw [h1] at h
  change _ = rootPoint r.x ((v : K) ^ 2) at h
  rw [← h, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, r.diagonal]
  rw [coe_mul, coe_mul, coe_inv, diag2_coe', r.upper]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  field_simp

/-- The single given matrix value determines all geometric values. -/
theorem UpperRootCoordinates.upper_apply [IsAlgClosed K] (c : K) :
    (M (b (rootPoint r.x c))).val = !![1, c * algebraMap F K t; 0, 1] := by
  by_cases hc : c = 0
  · subst c
    rw [rootPoint, map_zero, LocalRootGroup.scalarPoint_zero, MonObj.one_comp, map_one, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < (2 : ℕ))
  have hn : v ≠ 0 := fun h => hc (hv.symm.trans (by simp [h]))
  rw [← hv]
  exact r.upper_sq (Units.mk0 v hn)

/-- Read off the parameter from a matrix in the upper root subgroup. -/
def upperParameter (s : Fˣ) (A : SL(2, K)) : K :=
  A.val 0 1 / algebraMap F K s

theorem UpperRootCoordinates.upperParameter_leftInverse [IsAlgClosed K] :
    Function.LeftInverse (upperParameter t) (fun c => M (b (rootPoint r.x c))) := by
  intro c
  simp [upperParameter, r.upper_apply]

/-- Every normalized simple root map in these coordinates commutes with Galois. -/
theorem UpperRootCoordinates.rootPoint_smul [IsAlgClosed K] [CharZero K]
    (hi : Function.Injective M)
    (hs : ∀ (σ : K ≃ₐ[F] K) z, M (σ • z) =
      Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (M z))
    {x y : AdditiveGroup K ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G}
    (hx : IsNormalizedRootHom (p).inclusion ((p).rootDatum.root a) (pinnedRootVector (p) a) x)
    (hy : IsNormalizedRootHom (p).inclusion ((p).rootDatum.root a) (pinnedRootVector (p) a) y)
    (σ : K ≃ₐ[F] K) (c : K) :
    σ • b (rootPoint x c) = b (rootPoint y (σ c)) := by
  rw [hx.unique r.normalized, hy.unique r.normalized]
  apply hi
  rw [hs]
  apply Subtype.ext
  change (M (b (rootPoint r.x c))).val.map σ = _
  rw [r.upper_apply, r.upper_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Langlands.Endoscopy.EllipticSL2
