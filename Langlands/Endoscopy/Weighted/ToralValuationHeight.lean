import Langlands.Endoscopy.Weighted.UnramifiedCoveringStage
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.GroupScheme.Rational.CentralizerElementaryProduct
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.GroupScheme.Lie.RootOrbitCharacterDescent
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.LocalField.ValuativeInfinite
import Langlands.Representation.Plancherel.ParabolicLeviLogarithmBounds

/-! # Integral toral coordinates for valuations on the pinned Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard PrimeDescent Plancherel
open GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 80000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)
local notation "Ω" => SeparableClosure F

/-- A rational point of the pinning torus gives the same simultaneous character
valuations as the given Levi point. -/
theorem exists_torus_valuation (m : rationalPoints C.M) :
    ∃ t : rationalPoints C.P.torus.toGrp,
      rationalCharacterValuation C.M m = rationalCharacterValuation C.M
        (rationalPoints.map C.P.inclusion t) := by
  obtain ⟨ν, hν⟩ := C.P.exists_regularCocharacter fun σ => (C.levi.pinned σ).based
  have hu (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.M) :
      (Dynamic.unipotent χ).rationalPoints ≤ (rationalCharacterValuation C.M).ker := by
    intro x hx
    apply Multiplicative.toAdd.injective
    apply AddMonoidHom.ext
    intro ψ
    rw [rationalCharacterValuation_apply, rationalCharacterEval_eq_one_of_mem_unipotent _ χ hx,
      map_one]
    rfl
  have := C.redM.smooth
  have := C.redM.connectedSpace
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨z, hz, hm⟩ := Dynamic.exists_centralizer_mul_inv_mem
    (reductiveRationalPointDensity F C.M C.redM) (CommGroupScheme.groupHom ν ≫ C.P.inclusion)
    (rationalCharacterValuation C.M).ker (hu _) (hu _) m
  have ht : z ∈ (rationalPoints.map C.P.inclusion).range := C.P.centralizer_le_range ν hν _ hz
  obtain ⟨t, rfl⟩ := ht
  exact ⟨t, mul_inv_eq_one.mp (by rwa [MonoidHom.mem_ker, map_mul, map_inv] at hm)⟩

variable (t : rationalPoints C.P.torus.toGrp)

/-- Evaluate all geometric weights at a rational torus point. -/
def torusValue (x : D.X) : Ωˣ :=
  rationalCharacterEval (baseChangedCharacter F Ω C.P.torus (C.L.weight x))
    (rationalExtend F Ω C.P.torus.toGrp t)

theorem torusValue_add (x y : D.X) : C.torusValue t (x + y) = C.torusValue t x * C.torusValue t y := by
  simp only [torusValue, baseChangedCharacter, map_add, rationalCharacterEval_add]

theorem torusValue_fixed (x : D.X) :
    (C.torusValue t x : Ω) ∈ IntermediateField.fixedField π.proj.ker := by
  refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => ?_
  have he : characterLattice.galoisRepresentation F Ω C.P.torus σ (C.L.weight x) = C.L.weight x := by
    change (C.P.galoisAction σ).weightEquiv _ = _
    rw [C.levi.action, MonoidHom.mem_ker.mp hσ, map_one]
    rfl
  unfold torusValue
  rw [rationalCharacterEval_baseChangedCharacter,
    ← characterValue_galoisRepresentation_rationalBaseChangePoint, he]

theorem torusValue_restrict (χ : rationalCharacters C.M) :
    (C.torusValue t (LeviHeight.restrict C.P C.L χ) : Ω) =
      algebraMap F Ω (rationalCharacterEval χ (rationalPoints.map C.P.inclusion t) : F) := by
  rw [torusValue, rationalCharacterEval_baseChangedCharacter, LeviHeightProof.weight_restrict,
    Lie.characterValue_baseChange, affineBaseChangeEquiv_rationalBaseChangePoint,
    CocharacterDatum.characterValue_affineMap, ← GroupScheme.rationalCharacterEval_characterRestrict,
    rationalCharacterEval_coeff]
  rfl

variable {Q : UnramifiedStage F}

/-- The common finite unramified stage contains the values at all weights. -/
def stageValue (hQ : Q.Covers π) (x : D.X) : Q.Kˣ :=
  Units.mk0 (⟨C.torusValue t x, hQ (C.torusValue_fixed t x)⟩ : Q.K)
    (fun h => (C.torusValue t x).ne_zero (congrArg Subtype.val h))

/-- Integer order, with the negative sign of the Iwasawa height. -/
def torusOrder (hQ : Q.Covers π) : D.X →ₗ[ℤ] ℤ :=
  (AddMonoidHom.mk' (fun x => -(fieldOrderUnits Q.K (C.stageValue t hQ x)).toAdd) (by
    intro x y
    have h : C.stageValue t hQ (x + y) = C.stageValue t hQ x * C.stageValue t hQ y :=
      Units.ext (Subtype.ext (congrArg Units.val (C.torusValue_add t x y)))
    rw [h, map_mul, toAdd_mul, neg_add])).toIntLinearMap

theorem torusOrder_restrict (hQ : Q.Covers π) (χ : rationalCharacters C.M) :
    (C.torusOrder t hQ (LeviHeight.restrict C.P C.L χ) : ℝ) =
      valuationHeight C.M (rationalPoints.map C.P.inclusion t) χ := by
  let a := rationalCharacterEval χ (rationalPoints.map C.P.inclusion t)
  have he : (C.stageValue t hQ (LeviHeight.restrict C.P C.L χ) : Q.K) = algebraMap F Q.K (a : F) :=
    Subtype.ext (C.torusValue_restrict t χ)
  have h := Q.ord (a : F)
  rw [← he, fieldOrderUnits_ord, fieldOrderUnits_ord, WithTop.coe_eq_coe] at h
  change ((-(fieldOrderUnits Q.K (C.stageValue t hQ (LeviHeight.restrict C.P C.L χ))).toAdd :
    ℤ) : ℝ) = -((fieldOrderUnits F a).toAdd : ℝ)
  rw [h, Int.cast_neg]

/-- A single integral cocharacter represents the signed valuations of all
rational Levi characters under restriction to the fixed pinning torus. -/
theorem exists_cocharacter_valuationHeight (m : rationalPoints C.M) :
    ∃ y : D.Y, ∀ χ : rationalCharacters C.M,
      (D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ) y : ℝ) = valuationHeight C.M m χ := by
  obtain ⟨t, ht⟩ := C.exists_torus_valuation m
  obtain ⟨Q, hQ, -⟩ := UnramifiedStage.exists_covering π 1 one_pos
  obtain ⟨y, hy⟩ := D.datum.flip.toPerfPair.surjective (C.torusOrder t hQ)
  refine ⟨y, fun χ => ?_⟩
  have hv : valuationHeight C.M m =
      valuationHeight C.M (rationalPoints.map C.P.inclusion t) := by
    unfold valuationHeight
    rw [ht]
  rw [hv, ← C.torusOrder_restrict t hQ χ]
  exact congrArg (fun u : ℤ => (u : ℝ)) (DFunLike.congr_fun hy (LeviHeight.restrict C.P C.L χ))

end Langlands.Endoscopy.Weighted.LocalLevi
