import Langlands.Endoscopy.EllipticSL2.BoundaryPairing
import Langlands.Endoscopy.EllipticSL2.CoverFactor

/-! # Splitting boundaries from lifts to the elliptic SL₂ root cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  {d : F} [Fact (¬ IsSquare d)]

/-- A change in the diagonal factor may be absorbed by the upper root vector. -/
theorem diag2_mul_tits_scale (a s t : K) (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    diag2 (a * s) (mul_ne_zero ha hs) * tits t ht =
      diag2 a ha * tits (s * t) (mul_ne_zero hs ht) := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe', diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tits, mul_assoc, mul_comm, mul_left_comm]

variable (τ : Extension d →ₐ[F] K)

section Matrix

variable [CharZero K]

local notation "u" => τ ω
local notation "g" => eigenbasis (u) (eval_omega_ne_zero τ)

/-- The splitting expression with positive root datum `a` and pinning scale `t`. -/
def splittingMatrixOfDatum (a : (Extension d)ˣ) (t : Fˣ) (σ : K ≃ₐ[F] K) : SL(2, K) :=
  let ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
  let ha := (map_ne_zero_iff _ τ.injective).mpr a.ne_zero
  let m := if σ (u) = u then 1 else diag2 (τ a) ha * tits (algebraMap F K t) ht
  (g) * m * (Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g))⁻¹

omit [CharZero F] in
theorem splittingMatrixOfDatum_eq (a : (Extension d)ˣ) (s t : Fˣ)
    (ha : a.val = 2 * ω * algebraMap F (Extension d) (s : F)) (σ : K ≃ₐ[F] K) :
    splittingMatrixOfDatum τ a t σ = splittingMatrix τ (s * t) σ := by
  have hs := (map_ne_zero_iff _ (algebraMap F K).injective).mpr s.ne_zero
  have ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
  have he : τ a = 2 * u * algebraMap F K s := by rw [ha, map_mul, map_mul, map_ofNat, τ.commutes]
  unfold splittingMatrixOfDatum splittingMatrix
  dsimp only
  split_ifs
  · rfl
  congr 2
  convert diag2_mul_tits_scale (2 * u) (algebraMap F K s) (algebraMap F K t)
    (mul_ne_zero (by norm_num) (eval_omega_ne_zero τ)) hs ht using 2
  · congr 1
  · congr 1
    rw [Units.val_mul, map_mul]

end Matrix

variable {p : rootCover d} {x : (Extension d)ˣ}

/-- The rational scale specified by a representative of the regular lift. -/
def rootScale (hx : QuotientGroup.mk x = p.val.2) (hz : (rootProjection d p).val.val.im ≠ 0) : Fˣ :=
  Units.mk0 x.val.im (rootRepresentative_regular hx hz)

/-- The positive root datum selected by the regular lift. -/
def liftDatum (hx : QuotientGroup.mk x = p.val.2) (hz : (rootProjection d p).val.val.im ≠ 0) :
    (Extension d)ˣ :=
  Units.mk0 (x.val - star x.val) (by
    rw [← coverDatum]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (eval_omega_ne_zero (AlgHom.id F (Extension d))))
      ((map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr (rootRepresentative_regular hx hz)))

variable [IsSepClosure F K]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "H" => WeilGm.normOneCommGroupScheme A (Extension d)
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

/-- The full geometric image of the boundary for the datum of a lift. -/
theorem splittingBoundaryCocycle_lift [CharZero K] (t : Fˣ) (hx : QuotientGroup.mk x = p.val.2)
    (hz : (rootProjection d p).val.val.im ≠ 0) (σ : K ≃ₐ[F] K) :
    SpecialLinear.affinePointsEquiv (Fin 2) A R
      ((splittingBoundaryCocycle τ (rootScale hx hz * t)).val σ ≫ (schemeEmbed d).hom.hom) =
        splittingMatrixOfDatum τ (liftDatum hx hz) t σ := by
  rw [splittingBoundaryCocycle_matrix, splittingMatrixOfDatum_eq τ _ (rootScale hx hz) t
    (show (liftDatum hx hz).val = _ from (coverDatum x.val).symm)]

variable (hl : LocalClasses d) (t : Fˣ) {δ : SL(2, F)}

/-- The two-class sign for the root datum of a lift equals the pinned factor. -/
theorem classSign_lift (hx : QuotientGroup.mk x = p.val.2) (h : Matches (rootProjection d p) δ)
    {y : NormOneH1 F (Extension d) K}
    (hy : IsNormBoundary F (Extension d) K (orbitalUnit hl _ _ h) y) :
    (Data.SL2EllipticTorus.classSign F (Extension d) K
      (splittingBoundaryClass τ (rootScale hx h.1 * t)) y : ℂ) = pinnedRoot t p δ := by
  rw [splitting_classSign τ hl _ t _ _ h hy, pinnedRoot_representative hl t hx h,
    ← normWeight_splitting hl]
  rfl

/-- The difference of the two boundary classes, using any representative of the lift. -/
def rootBoundary (hx : QuotientGroup.mk x = p.val.2) (h : Matches (rootProjection d p) δ) :
    NormOneH1 F (Extension d) K :=
  letI := (H).comm
  splittingBoundaryClass τ (rootScale hx h.1 * t) /
    quadraticBoundaryClass F (Extension d) K (deg) τ (orbitalUnit hl _ _ h)

/-- Neither the embedding nor the representative affects the cohomology class. -/
theorem rootBoundary_eq (τ' : Extension d →ₐ[F] K) {x' : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) (hx' : QuotientGroup.mk x' = p.val.2)
    (h : Matches (rootProjection d p) δ) :
    rootBoundary τ hl t hx h = rootBoundary τ' hl t hx' h := by
  let := (H).comm
  obtain ⟨e, he, -⟩ := normBoundary F (Extension d) K
  unfold rootBoundary
  rw [← (he _ _).mpr (splittingBoundaryClass_spec τ (rootScale hx h.1 * t)),
    ← (he _ _).mpr (splittingBoundaryClass_spec τ' (rootScale hx' h.1 * t)),
    ← (he _ _).mpr (quadraticBoundaryClass_spec _ _ _ (deg) τ (orbitalUnit hl _ _ h)),
    ← (he _ _).mpr (quadraticBoundaryClass_spec _ _ _ (deg) τ' (orbitalUnit hl _ _ h))]
  obtain ⟨u, hu, hux⟩ := (QuotientGroup.eq_iff_div_mem (N := scalarNorms d)).mp (hx.trans hx'.symm)
  have hs : splittingUnit d (rootScale hx h.1 * t) =
      splittingUnit d (rootScale hx' h.1 * t) * u := by
    apply Units.ext
    change 4 * d * (x.val.im * t.val) = 4 * d * (x'.val.im * t.val) * u.val
    have heq : x = x' * scalarUnits d u := by
      rw [mul_comm, ← div_eq_iff_eq_mul, hux]
    rw [heq]
    simp [scalarUnits_val, mul_assoc, mul_comm, mul_left_comm]
  change u ∈ (Units.map (Algebra.norm F (S := Extension d))).range at hu
  have hm (r : Fˣ) : (QuotientGroup.mk (r * u) : Fˣ ⧸ (Units.map (Algebra.norm F (S := Extension d))).range) =
      QuotientGroup.mk r := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [mul_comm, mul_div_cancel_right]
    exact hu
  rw [hs, hm]

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Evaluate the pinned factor by the nontrivial dual element on the norm-one torus. -/
theorem rootBoundary_pairing (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ) (v : ℂˣ) :
    HasTorusValue F K H (quadraticKappa F (Extension d) K (deg) τ) (rootBoundary τ hl t hx h) v ↔
      (v : ℂ) = pinnedRoot t p δ := by
  let := (H).comm
  rw [rootBoundary, Data.SL2EllipticTorus.quadraticKappa_pairing_div,
    ← classSign_lift τ hl t hx h (quadraticBoundaryClass_spec _ _ K (deg) τ (orbitalUnit hl _ _ h))]
  exact ⟨fun e => congrArg Units.val e.symm, fun e => Units.ext e.symm⟩

end Local
end Langlands.Endoscopy.EllipticSL2
