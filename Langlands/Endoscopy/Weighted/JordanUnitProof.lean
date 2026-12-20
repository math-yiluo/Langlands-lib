import Langlands.Endoscopy.Weighted.JordanUnit
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.JordanSupportProof
import Langlands.Endoscopy.Weighted.JordanLogarithmProof
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.HyperspecialExponentialProof
import Langlands.GroupScheme.Rational.LocalFieldLinearTopologyProof

/-! # Restriction of the unit using the integral fixed group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

private theorem closed_preimage {A D X : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [Group D] [TopologicalSpace D]
    {B : TwistedSpace A X} {f : D →* A} (hf : Continuous f) {δ ξ : X} {g : A}
    (h : δ = B.left g ξ) (hc : ∀ d, f d ∈ B.centralizer ξ)
    (S : Subgroup D) (hS : ∀ d, d ∈ S ↔ f d ∈ B.centralizer δ) : IsClosed (S : Set D) := by
  have he : (S : Set D) = {d | g * f d * g⁻¹ = f d} := by
    ext d
    rw [SetLike.mem_coe, hS, h, B.mem_centralizer_iff_ad_eq, B.ad_left]
    change g * B.ad ξ (f d) * g⁻¹ = f d ↔ _
    rw [(B.mem_centralizer_iff_ad_eq ξ (f d)).mp (hc d)]
    rfl
  rw [he]
  exact isClosed_eq ((continuous_const.mul hf).mul continuous_const) hf

private theorem same_indicator {A D : Type*} {K : Set A} {L : Set D} {x : A} {y : D}
    (h : y ∈ L ↔ x ∈ K) : K.indicator (fun _ => (1 : ℂ)) x = L.indicator (fun _ => (1 : ℂ)) y := by
  classical
  simp only [Set.indicator, h]

set_option maxHeartbeats 800000 in
/-- The orbit support and the test on the centralizer, before quotient integration. -/
theorem jordanUnitOfIntegralFixed (hlog : JordanLogarithmStatement.{u, v, w})
    (hfix : IntegralFixedStatement.{u}) (hexp : HyperspecialExponentialStatement.{u}) :
    JordanUnitStatement.{u, v, w} := by
  intro F _ _ _ _ _ G hG M hM
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (rationalPoints G) := (localFieldLinearTopology F G).1
  let : T2Space (rationalPoints G) := (localFieldLinearTopology F G).2.1
  intro hb X H _ _ B U hK i j r δ ξ g h hξ α hα hI D k hk
  obtain ⟨ha, _, hDall⟩ := hlog F G hG hb B i j r δ ξ g h α hα
  obtain ⟨_, hD, hf, hbD, hc, hu, hYall⟩ := hDall D k hk
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  let := rationalAdjointAction D
  let f := rationalPoints.map k
  obtain ⟨m, hm, hp, ht⟩ := h.finite
  obtain ⟨⟨N, e, hN, he, hi⟩, hcoset⟩ := hfix F G hG M hM hb α m hm hp (ha m ht) hI D k hk
  have htest := (jordanSupport _ (residueChar_prime F).pos B U i j r δ ξ g h).2 hξ
  rw [← hK] at hi hcoset
  refine ⟨hD, hf, ?_, hu, N, e, hN, he, hi, ?_⟩
  · intro x hx
    have hxK := ((htest x).1.mp hx).1
    rw [← hα] at hxK
    obtain ⟨d, κ, hκ, hd⟩ := hcoset x hxK
    exact ⟨d, κ, hκ, hd⟩
  intro Y hY
  obtain ⟨hYG, hGg, hstab⟩ := hYall Y hY
  obtain ⟨hY, d, hd, hdg⟩ := hY
  refine ⟨closed_preimage hf.continuous h.factor hc _ hstab, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hstab x).mp hx
  · intro x
    rw [(htest (f x)).2 (hc x)]
    apply same_indicator
    have hconj := (exponentialNaturality F D).2 x⁻¹ Y
    have hY' : IsTopNilpotent D (x⁻¹ • Y) := hconj.1 hY
    have hd' : IsLieExponential D (x⁻¹ • Y) (x⁻¹ * d * x) := by
      have he' := hconj.2 d hd
      rw [inv_inv] at he'
      exact he'
    rw [hexp F D hD N hN hbD _ _ hY' hd', hi, Subgroup.mem_comap,
      map_mul, map_mul, map_inv, hdg]
    rfl
  · rw [hexp F D hD N hN hbD _ _ hY hd, hi, Subgroup.mem_comap, hdg]
  · rw [hK]
    exact hexp F G hG M hM hb _ _ hYG hGg

/-- Restriction of the twisted hyperspecial unit to the connected fixed group,
from the logarithm, integral fixed-group and hyperspecial exponential theorems. -/
theorem jordanUnit : JordanUnitStatement.{u, v, w} :=
  jordanUnitOfIntegralFixed jordanLogarithm integralFixed hyperspecialExponential

end Langlands.Endoscopy.Weighted
