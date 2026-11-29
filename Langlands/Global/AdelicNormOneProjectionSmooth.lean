import Langlands.Global.AdelicCentralLogParameter
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Global.AdelicSplitCenterQuotient

/-! # Smooth norm-one retraction on the archimedean factor -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.PositiveRealTorus

open Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  {r : ℕ} (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift.{u} (Fin r)))

local notation "pt" => positivePointMap F G T i
local notation "p" => positiveFactor F G T i hi _ e

/-- The positive factor on infinite points, viewed inside the original infinite group. -/
def infinitePositiveFactor : InfiniteAdelicGroupPoints F G →* InfiniteAdelicGroupPoints F G :=
  (infinite F G).toMonoidHom.comp
    ((pt).toMonoidHom.comp ((p).toMonoidHom.comp (ofInfinite F G).toMonoidHom))

variable (hc : IsCentral i)

local notation "π" => normOneProjection F G T i hi _ e hc

/-- The norm-one factor on infinite points, viewed inside the original infinite group. -/
def infiniteNormOneProjection : InfiniteAdelicGroupPoints F G →* InfiniteAdelicGroupPoints F G :=
  (infinite F G).toMonoidHom.comp
    ((normOneSubgroup F G).subtype.comp ((π).toMonoidHom.comp (ofInfinite F G).toMonoidHom))

/-- Taking the norm-one factor preserves the finite adelic component. -/
theorem finite_normOneProjection (g : AdelicGroupPoints F G) :
    finite F G ((π g : normOneSubgroup F G) : AdelicGroupPoints F G) = finite F G g := by
  have hT : IsSplitTorus T.toGrp := ⟨(ULift.{u} (Fin r)), inferInstance, ⟨e⟩⟩
  rw [normOneProjection_apply, normOneFactor_val, map_mul, map_inv,
    finite_positivePointMap F T i hT, inv_one, one_mul]

/-- On any finite fibre the norm-one projection acts by the infinite endomorphism
and one fixed infinite translation. -/
theorem normOneProjection_pair (x : InfiniteAdelicGroupPoints F G) (b : FiniteAdelicGroupPoints F G) :
    ((π (pair F G x b) : normOneSubgroup F G) : AdelicGroupPoints F G) =
      pair F G (infiniteNormOneProjection F G T i hi e hc x *
        infinite F G ((π (ofFinite F G b) : normOneSubgroup F G) : AdelicGroupPoints F G)) b := by
  apply (split F G).injective
  simp only [split_apply, infinite_pair, finite_pair, finite_normOneProjection]
  congr 1
  have hpair : pair F G x b = ofInfinite F G x * ofFinite F G b := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
  rw [hpair, map_mul]
  change infinite F G
    (((π (ofInfinite F G x) : normOneSubgroup F G) : AdelicGroupPoints F G) *
      ((π (ofFinite F G b) : normOneSubgroup F G) : AdelicGroupPoints F G)) = _
  rw [map_mul]
  rfl

/-- The two archimedean factors multiply to the original point. -/
theorem infinitePositiveFactor_mul_infiniteNormOneProjection (x : InfiniteAdelicGroupPoints F G) :
    infinitePositiveFactor F G T i hi e x * infiniteNormOneProjection F G T i hi e hc x = x := by
  change infinite F G (pt (p (ofInfinite F G x))) *
    infinite F G ((π (ofInfinite F G x) : normOneSubgroup F G) : AdelicGroupPoints F G) = x
  rw [← map_mul, normOneProjection_apply, positivePointMap_mul_normOneFactor, infinite_ofInfinite]

omit hc in
/-- The positive archimedean factor commutes with all infinite points. -/
theorem commute_infinitePositiveFactor (hcentral : IsCentral i)
    (x y : InfiniteAdelicGroupPoints F G) :
    Commute (infinitePositiveFactor F G T i hi e x) y := by
  have h := (positivePointMap_commute F G T i hcentral (p (ofInfinite F G x)) (ofInfinite F G y)).map
    (infinite F G).toMonoidHom
  change Commute (infinitePositiveFactor F G T i hi e x) (infinite F G (ofInfinite F G y)) at h
  rwa [infinite_ofInfinite] at h

set_option maxHeartbeats 1700000 in
omit [IsAffine G.X.left] in
/-- The logarithm of every positive coordinate is a fixed rational character logarithm
of the original point divided by one positive integer. -/
theorem exists_logarithmicPoint_eq_positiveFactor :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : (ULift.{u} (Fin r)) → rationalCharacters G, ∀ g : AdelicGroupPoints F G,
      pt (p g) = logarithmicPoint F G T i e (fun j => characterLog F G g (χ j) / (n : ℝ)) := by
  classical
  obtain ⟨m, hm, hχ⟩ := exists_characterNorm_full F T i e
  choose χ hχ using hχ
  let n := m * Module.finrank ℚ F
  have hn : 0 < n := Nat.mul_pos hm Module.finrank_pos
  refine ⟨n, hn, χ, fun g => ?_⟩
  obtain ⟨a, ha⟩ := fullIntrinsic_surjective F T _ e (p g)
  let b := normOneFactor F G T i hi _ e g
  have hb : pt (p g) * b.val = g := positivePointMap_mul_normOneFactor F G T i hi _ e g
  have hLog (j : (ULift.{u} (Fin r))) : characterLog F G g (χ j) / (n : ℝ) = Real.log ((a j : ℝ≥0) : ℝ) := by
    have hNorm : characterNorm F G (χ j).toMul g = a j ^ n := by
      rw [← hb, map_mul, (mem_normOneSubgroup F G b.val).mp b.property, mul_one, ← ha]
      exact hχ j a
    rw [characterLog_apply, hNorm, Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow]
    apply (div_eq_iff (by exact_mod_cast hn.ne')).mpr
    ring
  unfold logarithmicPoint
  rw [show (fun j => expUnit (characterLog F G g (χ j) / (n : ℝ))) = a from
    funext fun j => (congrArg expUnit (hLog j)).trans (expUnit_log (a j)), ha]

set_option maxHeartbeats 1600000 in
/-- The positive archimedean factor is smooth in the original ambient manifold. -/
theorem contMDiff_infinitePositiveFactor {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞ (infinitePositiveFactor F G T i hi e) := by
  intro _ _
  obtain ⟨n, _, χ, hEq⟩ := exists_logarithmicPoint_eq_positiveFactor F G T i hi e
  let L (x : InfiniteAdelicGroupPoints F G) (j : (ULift.{u} (Fin r))) := characterLog F G (ofInfinite F G x) (χ j) / (n : ℝ)
  have hL : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, (ULift.{u} (Fin r)) → ℝ) ∞ L := by
    apply contMDiff_pi_module_iff.mpr
    intro j
    change ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
      (fun x => characterLog F G (ofInfinite F G x) (χ j) / (n : ℝ))
    exact (contMDiff_infiniteCharacterLog F G hsmooth (χ j)).div_const _
  have h := (contMDiff_infinite_logarithmicPoint F G T i e hsmooth).comp hL
  convert h using 1
  funext x
  exact congrArg (infinite F G) (hEq (ofInfinite F G x))

/-- Removing the positive split centre gives a smooth endomorphism of the original
infinite adelic group. -/
def InfiniteNormOneProjectionSmoothStatement {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) : Prop :=
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞ (infiniteNormOneProjection F G T i hi e hc)

set_option maxHeartbeats 1200000 in
theorem contMDiff_infiniteNormOneProjection {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) :
    InfiniteNormOneProjectionSmoothStatement F G T i hi e hc hsmooth := by
  unfold InfiniteNormOneProjectionSmoothStatement
  intro _ _
  let := smoothLieGroup F G hsmooth
  have hEq : (infiniteNormOneProjection F G T i hi e hc : _ → _) =
      fun x => (infinitePositiveFactor F G T i hi e x)⁻¹ * x := by
    funext x
    let a := infinitePositiveFactor F G T i hi e x
    let b := infiniteNormOneProjection F G T i hi e hc x
    calc
      b = a⁻¹ * (a * b) := (inv_mul_cancel_left a b).symm
      _ = a⁻¹ * x := congrArg (a⁻¹ * ·)
        (infinitePositiveFactor_mul_infiniteNormOneProjection F G T i hi e hc x)
  rw [hEq]
  exact (contMDiff_infinitePositiveFactor F G T i hi e hsmooth).inv.mul contMDiff_id

end Langlands.Global.PositiveRealTorus
