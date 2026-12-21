import Langlands.Stabilization.Geometric.Descent.StableConjugacy
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer

/-! # Central translations of stable semisimple classes -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open TwistedElliptic (Geom Gal geometricPoint)

variable {F : Type u} [Field F] [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- Rational translations of a second lift into the stable class of the first. -/
def stableTranslations (i : Z.toGrp ⟶ G) (hG : IsConnectedReductive G)
    (x y : rationalPoints G) : Set (rationalPoints Z.toGrp) :=
  {z | StableConjugate hG x (rationalPoints.map i z * y)}

/-- In the connected case the diagonal fibre equals the geometric stabilizer. -/
theorem stableTranslations_self (hi : IsCentral i) (hG : IsConnectedReductive G)
    (x : rationalPoints G) (hc : IsConnectedReductive (fullCentralizer hG x).group) :
    stableTranslations i hG x x = (extendedClassStabilizer hi x (AlgebraicClosure F) : Set _) := by
  ext z
  rw [stableTranslations, Set.mem_ofPred_eq, stableConjugate_iff_isConj hG x _ hc,
    SetLike.mem_coe, mem_extendedClassStabilizer, isConj_iff, isConj_iff]
  let e := baseChangeCoeffEquiv F (AlgebraicClosure F) G
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, e.injective ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply, e,
      baseChangeCoeffEquiv_rationalExtend, geometricPoint] using hg
  · rintro ⟨g, hg⟩
    refine ⟨e g, ?_⟩
    simpa only [map_mul, map_inv, e, baseChangeCoeffEquiv_rationalExtend, geometricPoint]
      using congrArg e hg

namespace CentralQuotient

variable (h : CentralQuotient i q)

/-- The geometric Galois discrepancy can be tested after projection by `q`. -/
theorem discrepancy_iff (hcomp : RationalComponentRatioStatement.{u}) (x : rationalPoints G)
    (g : Geom G) (σ : Gal F) :
    geomMap q g * (conjugate F (AlgebraicClosure F) Q σ (geomMap q g))⁻¹ ∈
      geomNeutral h.target (rationalPoints.map q x) ↔
    g * (conjugate F (AlgebraicClosure F) G σ g)⁻¹ ∈ geomNeutral h.source x := by
  rw [← geomMap_conjugate, ← map_inv, ← map_mul]
  unfold geomNeutral
  rw [(hcomp F Z G Q i q h x).1, range_descendantι]
  exact Iff.rfl

/-- Lift a transporter. Its endpoint is rational because the discrepancies
centralize the source. The two endpoints over the same section then differ by a
unique rational central translation. -/
theorem stableTranslations_nonempty_iff (hcomp : RationalComponentRatioStatement.{u})
    (x y : rationalPoints G) :
    (stableTranslations i h.source x y).Nonempty ↔
      StableConjugate h.target (rationalPoints.map q x) (rationalPoints.map q y) := by
  constructor
  · rintro ⟨z, g, hg, hσ⟩
    refine ⟨geomMap q g, ?_, fun σ => (h.discrepancy_iff hcomp x g σ).mpr (hσ σ)⟩
    have hz : rationalPoints.map q (rationalPoints.map i z) = 1 := by
      rw [← MonoidHom.mem_ker, h.kernel]
      exact ⟨z, rfl⟩
    rw [geometricPoint_map, ← map_inv, ← map_mul, ← map_mul, hg, ← geometricPoint_map,
      map_mul, hz, one_mul]
  · rintro ⟨d, hd, hσ⟩
    obtain ⟨g, rfl⟩ := inducedTorusQuotientPointSurjectivity F (AlgebraicClosure F) Z G Q i q
      h.induced h.closed h.central h.source h.target h.quotient d
    have hb := fun σ => (h.discrepancy_iff hcomp x g σ).mp (hσ σ)
    have hf : ∀ σ : Gal F, conjugate F (AlgebraicClosure F) G σ
        (g⁻¹ * geometricPoint x * g) = g⁻¹ * geometricPoint x * g := by
      intro σ
      rw [map_mul, map_mul, map_inv, conjugate_geometricPoint]
      have he := congrArg (fun a : Geom G => g⁻¹ * a * conjugate F (AlgebraicClosure F) G σ g)
        (geomNeutral_commute (hb σ))
      simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at he
      exact he
    obtain ⟨a, ha⟩ := exists_geometricPoint_of_fixed h.source _ hf
    have he : rationalPoints.map q a = rationalPoints.map q y := by
      apply geometricPoint_injective h.target
      rw [geometricPoint_map, ha, map_mul, map_mul, map_inv, ← geometricPoint_map]
      exact hd
    obtain ⟨z, hz, -⟩ := h.same_section a y he
    exact ⟨z, g, by rw [hz, ha], hb⟩

/-- The fixed-lift form of the stable comparison for a z-extension. -/
theorem zExtension_stable_iff (hcomp : RationalComponentRatioStatement.{u})
    (hss : SemisimpleCentralizerStatement.{u}) (hz : IsZExtension i q)
    (x y : rationalPoints G) (hx : SemisimplePoint.IsSemisimple x) :
    StableConjugate hz.target_reductive (rationalPoints.map q x) (rationalPoints.map q y) ↔
      ∃ z : rationalPoints Z.toGrp,
        IsConj (geometricPoint x) (geometricPoint (rationalPoints.map i z * y)) := by
  have hc := (hss F G hz.source_reductive x hx).2 hz.derived_simplyConnected
  rw [← (ofZExtension hz).stableTranslations_nonempty_iff hcomp x y]
  exact exists_congr fun z => stableConjugate_iff_isConj hz.source_reductive x _ hc

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
