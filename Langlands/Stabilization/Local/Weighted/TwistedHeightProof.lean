import Langlands.Stabilization.Local.Weighted.TwistedHeightStatement

/-! # Twisted conjugacy and the support of the geometric weight -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local HarmonicAnalysis
open QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G)

theorem twistedHeight_val (g : rationalPoints G) (χ : FixedCharacter θ) :
    ((twistedHeight θ).height g).val χ = (localHeight G g).toAdd χ.val := by
  change ((0 : HeightImage θ) + (twistedLog θ).rangeRestrict (Additive.ofMul g)).val χ = _
  rw [zero_add]
  rfl

theorem twistedHeight_conj (g x : rationalPoints G) :
    (twistedHeight θ).height ((rationalTwist θ).conj g x) = (twistedHeight θ).height x := by
  apply Subtype.ext
  funext χ
  rw [twistedHeight_val, twistedHeight_val]
  change (localHeight G (g⁻¹ * x * rationalPoints.map θ.hom g)).toAdd χ.val = _
  rw [map_mul (localHeight G), map_mul (localHeight G), map_inv (localHeight G)]
  change -(localHeight G g).toAdd χ.val + (localHeight G x).toAdd χ.val +
    (localHeight G (rationalPoints.map θ.hom g)).toAdd χ.val = _
  rw [← localHeight_restrict, χ.property]
  abel

private theorem orbit_cut (x : rationalPoints G) {H : Subgroup (rationalPoints G)}
    (h : H ≤ (rationalTwist θ).centralizer x) (ω : rationalPoints G →* ℂˣ)
    (b : HeightImage θ → ℂ) (f : SchwartzBruhat (rationalPoints G)) (q : LeftQuotient H) :
    weightedOrbit (rationalTwist θ) x h ω ((twistedHeight θ).compactCut b f) q =
      b ((twistedHeight θ).height x) * weightedOrbit (rationalTwist θ) x h ω f q := by
  unfold weightedOrbit
  by_cases hc : H ≤ ω.ker
  · simp only [dite_eq_left hc]
    induction q using Quotient.inductionOn with
    | _ g =>
      rw [descend_mk, descend_mk]
      change (ω g : ℂ) * (b ((twistedHeight θ).height ((rationalTwist θ).conj g x)) *
        f ((rationalTwist θ).conj g x)) = _
      rw [twistedHeight_conj, mul_left_comm]
  · simp only [dite_eq_right hc, Pi.zero_apply, mul_zero]

set_option maxHeartbeats 600000 in
theorem twistedHeightLaws : TwistedHeightLaws := by
  intro F _ _ _ _ G _ _ θ C
  refine ⟨?_, ?_, ?_, twistedHeight_conj θ, ?_⟩
  · intro g χ
    unfold C
    rw [twistedHeight_val, exp_localHeight]
  · intro a
    obtain ⟨g, hg⟩ := (twistedLog θ).rangeRestrict_surjective a
    refine ⟨g.toMul, ?_⟩
    change 0 + (twistedLog θ).rangeRestrict g = a
    rw [zero_add, hg]
  · intro x y
    change C.height x = C.height y ↔ C.linear (Additive.ofMul x - Additive.ofMul y) = 0
    rw [map_sub, sub_eq_zero]
    exact add_right_inj C.origin
  · intro _ M _ _ τ I _ V _ _ _ _ _ D dV _ p S hs dg m ω J Jac a
    have cut : ∀ b f, J (C.compactCut b f) = b a * J f := by
      intro b f
      have hd (q : LeftQuotient (neutralPoints S.i)) :
          D.density dV S hs ω (C.compactCut b f) q = b a * D.density dV S hs ω f q := by
        unfold ParabolicHeights.density C
        rw [orbit_cut, mul_assoc]
      unfold J ParabolicHeights.semisimpleJ
      simp_rw [hd]
      rw [integral_const_mul, mul_left_comm]
    have he (f) : J (C.compactCut (HeightChart.point a) f) = J f := by
      rw [cut]
      simp [HeightChart.point]
    refine ⟨cut, he, ?_⟩
    intro f g hg
    rw [← he g]
    change J _ = J (C.slice a f)
    congr 1
    apply Subtype.ext
    funext x
    change HeightChart.point a (C.height x) * g x = HeightChart.point a (C.height x) * f.val x
    by_cases hx : C.height x = a
    · rw [hg x hx]
    · simp [HeightChart.point, hx]

end Langlands.Stabilization.Local.Weighted
