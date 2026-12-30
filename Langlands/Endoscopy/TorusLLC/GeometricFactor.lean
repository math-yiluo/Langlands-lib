import Langlands.Endoscopy.TorusLLC.FiniteMatchLaws
import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # The finite section formula on geometric points -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle GroupExtensionPushout
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hs : IsSplitTorus (baseChanged F K T).toGrp)
    {W : Type} [Group W] [TopologicalSpace W] (projW : W →ₜ* Gal(AlgebraicClosure F/F))
    {q : W →* Gal(K/F)}
    (hq : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (q w x))
    [FiniteDimensional F K] (s : Section q) (r : q.ker →* Kˣ)
    (hr : ∀ (w : W) (n : q.ker), r (conjugateKernel q w n) = q w • r n)

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "ρ" => torusAction F (AlgebraicClosure F) T
local notation "Ω" => AlgebraicClosure F
local notation "Y" => cocharacterLattice (baseChanged F Ω T)

/-- Embed the coefficient homomorphism into the geometric units. -/
def geometricUnits (a : q.ker →* Kˣ) : q.ker →* (AlgebraicClosure F)ˣ :=
  (Units.map (algebraMap K Ω).toMonoidHom).comp a

/-- The cochain evaluated with a single character of geometric points. -/
def geometricFactor (h : IsSplitTorus (baseChanged F K T).toGrp)
    (t : Section q) (a : q.ker →* Kˣ) (φ : Points F Ω T →* ℂˣ) : W → AnalyticDual ρ :=
  factorDual F K T h t a (φ.comp (GaloisPoint.relativeExtend F K Ω T.toGrp))

omit [FiniteDimensional F K] in
include hs hq in
lemma action_eq_of_quotient_eq {x y : W} (he : q x = q y) (ν : Y) :
    (ρ) (projW x) ν = (ρ) (projW y) ν := by
  obtain ⟨ν₀, rfl⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 ν
  have e := cocharacterLattice.towerExtension_galois F K Ω T hs (q x) (projW x) (hq x) ν₀
  rw [he] at e
  exact e.symm.trans (cocharacterLattice.towerExtension_galois F K Ω T hs (q y) (projW y) (hq y) ν₀)

include hq in
lemma geometricFactor_apply (φ : Points F Ω T →* ℂˣ) (w : W) (ν : Y) :
    AnalyticDual.coordinates ρ (geometricFactor F K T hs s r φ w) ν =
      ∏ g : Gal(K/F), φ (unitPoint F Ω T ((ρ) (projW (s g)) ν)
        (geometricUnits F K r (s.factor g w))) := by
  obtain ⟨ν₀, rfl⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 ν
  change coord F K T (geometricFactor F K T hs s r φ w) ν₀ = _
  rw [geometricFactor, coord_factorDual, factorProduct]
  refine Finset.prod_congr rfl fun g _ => ?_
  have e := cocharacterLattice.towerExtension_galois F K Ω T hs (q (s g)) (projW (s g)) (hq (s g)) ν₀
  rw [s.map_apply] at e
  rw [MonoidHom.comp_apply, ← show cocharacterLattice.towerExtension F K Ω T
    (cocharacterLattice.galoisRepresentation F K T g ν₀) =
      (ρ) (projW (s g)) (cocharacterLattice.towerExtension F K Ω T ν₀) from e]
  apply congrArg φ
  have a (L : Type) [Field L] [Algebra F L] (ν₀ : cocharacterLattice (baseChanged F L T)) (x : Lˣ) :
      unitPoint F L T ν₀ x = Weighted.ScalarPoints.atUnit F L T ν₀ x :=
    (Weighted.ScalarPoints.atUnit_tensor ν₀ x).symm
  rw [a, a]
  exact (Weighted.ScalarPoints.extend_atUnit (K := Ω) _ _).symm

variable [IsAffine T.X.left]

lemma Matches.geometric_iff {z : ordinaryCocycles ρ projW} {χ : TorusPoints F T →* ℂˣ}
    (hz : Matches F K T hs projW s r z χ) (φ : Points F Ω T →* ℂˣ) :
    (∀ x, χ x = φ (GaloisPoint.extend F Ω T.toGrp x)) ↔
      ∃ b : AnalyticDual ρ, ∀ w,
        geometricFactor F K T hs s r φ w = b * z.val w * (projW w • b⁻¹) := by
  have e := hz (φ.comp (GaloisPoint.relativeExtend F K Ω T.toGrp))
  simp only [MonoidHom.comp_apply, GaloisPoint.relativeExtend_extend] at e
  exact e

section Naturality

variable (U : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ U)

omit [IsAffine T.X.left] [Algebra K Ω] [IsScalarTower F K Ω] [FiniteDimensional F K] in
lemma unitPoint_map (ν : M) (a : Kˣ) :
    affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
      (unitPoint F K T ν a) = unitPoint F K U (torusLatticeHom F K f ν) a := by
  let x := (unitsPointEquiv K (Additive.ofMul a)).toMul ≫ (CommGroupScheme.groupHom ν).hom.hom
  exact (GaloisPointComparison.baseChangeCoeffEquiv_map F K (CommGroupScheme.groupHom f) x).symm.trans
    (by
      apply congrArg (GaloisPointComparison.baseChangeCoeffEquiv F K U.toGrp)
      rw [rationalPoints.map_apply]
      dsimp only [x]
      rw [Category.assoc]
      rfl)

variable (hu : IsSplitTorus (baseChanged F K U).toGrp)
local notation "τ" => torusAction F Ω U
local notation "fY" => torusLatticeHom F Ω f
local notation "fΩ" => affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F Ω)

omit [IsAffine T.X.left] in
include hq in
lemma geometricFactor_map (φ : Points F Ω U →* ℂˣ) (w : W) :
    geometricFactor F K T hs s r (φ.comp fΩ) w =
      analyticPull fY (geometricFactor F K U hu s r φ w) := by
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  change AnalyticDual.coordinates ρ (geometricFactor F K T hs s r (φ.comp fΩ) w) m.toAdd =
    AnalyticDual.coordinates τ (geometricFactor F K U hu s r φ w) (fY m.toAdd)
  rw [geometricFactor_apply F K T hs projW hq, geometricFactor_apply F K U hu projW hq]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [MonoidHom.comp_apply, unitPoint_map, (fY).isIntertwining]

variable [IsAffine U.X.left] [TopologicalSpace F]

include hq in
theorem Matches.natural {z : ordinaryCocycles ρ projW} {u : ordinaryCocycles τ projW}
    {χ : TorusPoints F T →* ℂˣ} {ψ : TorusPoints F U →* ℂˣ}
    (hz : Matches F K T hs projW s r z χ) (hu' : Matches F K U hu projW s r u ψ)
    (he : ∀ w, z.val w = analyticPull fY (u.val w)) (x : TorusPoints F T) :
    χ x = ψ (pointsHom f x) := by
  obtain ⟨φ, hφ⟩ := exists_point_extension F Ω U ψ
  obtain ⟨b, hb⟩ := (Matches.geometric_iff F K U hu projW s r hu' φ).mp hφ
  have hx := (Matches.geometric_iff F K T hs projW s r hz (φ.comp fΩ)).mpr (by
    refine ⟨analyticPull fY b, fun w => ?_⟩
    rw [geometricFactor_map F K T hs projW hq s r U f hu, hb, he, map_mul, map_mul,
      analyticPull_smul, map_inv])
  rw [hx, hφ, MonoidHom.comp_apply]
  exact congrArg φ (DFunLike.congr_fun
    (affinePointsTarget_naturality T.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.ofHom (Algebra.ofId F Ω))) x).symm

end Naturality

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
