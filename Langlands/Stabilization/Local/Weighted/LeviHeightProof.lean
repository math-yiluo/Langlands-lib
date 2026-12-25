import Langlands.Stabilization.Local.Weighted.LeviHeightStatement
import Langlands.Stabilization.Local.Weighted.TwistedHeightProof
import Langlands.GroupScheme.Rational.CharacterLine

/-! # Height compatibility for the parabolic test integral -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ)

theorem twistedHeight_mul (θ : G ≅ G) (x y : rationalPoints G) :
    (twistedHeight θ).height (x * y) = (twistedHeight θ).height x + (twistedHeight θ).height y := by
  simp only [HeightChart.height, twistedHeight, zero_add]
  exact map_add (twistedLog θ).rangeRestrict (Additive.ofMul x) (Additive.ofMul y)

theorem twistedHeight_auto (θ : G ≅ G) (x : rationalPoints G) :
    (twistedHeight θ).height (rationalPoints.map θ.hom x) = (twistedHeight θ).height x := by
  apply Subtype.ext
  funext χ
  rw [twistedHeight_val, twistedHeight_val, ← localHeight_restrict, χ.property]

theorem leviHeightLinear_point (m : rationalPoints M) :
    leviHeightLinear L ((twistedHeight τ).height m) = (twistedHeight θ).height (L.chart.i m) := by
  apply Subtype.ext
  funext χ
  change ((twistedHeight τ).height m).val (leviFixedCharacter L χ) = _
  rw [twistedHeight_val, twistedHeight_val, L.points, ← localHeight_restrict]
  rfl

theorem leviHeight_point (m : rationalPoints M) :
    leviHeight L ((twistedHeight τ).height m) = (twistedHeight θ).height (L.chart.j m) := by
  rw [leviHeight, leviHeightLinear_point, L.origin, twistedHeight_mul]

omit [LocallyOfFiniteType M.X.hom] in
theorem twistedHeight_radical (u : L.chart.U) : (twistedHeight θ).height u.val = 0 := by
  rcases u with ⟨u, hu⟩
  change (twistedHeight θ).height u = 0
  rw [L.range] at hu
  obtain ⟨n, hn⟩ := hu
  rw [← hn]
  apply Subtype.ext
  funext χ
  rw [twistedHeight_val, ← localHeight_restrict,
    L.unipotent.1.isUnipotent.rationalCharacter_eq_zero
      (characterRestrict (L.radical ≫ L.incl) χ.val), map_zero]
  rfl

theorem leviHeightLaws : LeviHeightLaws.{u} := by
  intro F _ _ _ _ G M _ _ _ _ θ τ L C D
  refine ⟨leviHeightLinear_point L, leviHeight_point L, twistedHeight_radical L, ?_, ?_⟩
  · intro ω f b m
    let x := L.chart.j m
    have hx (z : L.chart.U × L.chart.K) :
        C.height ((rationalTwist θ).conj z.2.val ((rationalTwist θ).right x z.1.val)) =
          leviHeight L (D.height m) := by
      unfold C D
      rw [twistedHeight_conj, leviHeight_point]
      change (twistedHeight θ).height (x * rationalPoints.map θ.hom z.1.val) = _
      rw [twistedHeight_mul, twistedHeight_auto, twistedHeight_radical, add_zero]
    unfold ParabolicChart.constant
    rw [mul_left_comm (b _) _ (∫ _ : L.chart.U × L.chart.K, _ ∂_)]
    apply congrArg ((L.chart.root m : ℂ) * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    let y := (rationalTwist θ).conj z.2.val ((rationalTwist θ).right x z.1.val)
    change (ω z.2.val : ℂ) * (b (C.height y) * f y) = _
    rw [show C.height y = _ from hx z, mul_left_comm]
  · intro N _ _ σ K P h
    funext a
    obtain ⟨n, rfl⟩ := (twistedHeightLaws.{u,0,0} σ).2.1 a
    rw [Function.comp_apply, leviHeight_point, leviHeight_point, leviHeight_point, h]

end Langlands.Stabilization.Local.Weighted
