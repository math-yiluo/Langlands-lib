import Langlands.Endoscopy.Weighted.CoverPositiveLevel
import Langlands.Endoscopy.Weighted.CoverPowerReduction
import Langlands.Endoscopy.Weighted.CoverCongruenceMass

/-! # Positive levels under a central product -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel Topology NNReal

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverReduction.PowerData
open GroupScheme CentralProjection CharZeroLocalField SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] actualDescentPointTop descentPointGroup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {A : CoverReduction i M N} (B : A.PowerData)

/-- Lift the prescribed power of a rational point to a pair of rational points. -/
def lift (x : rationalPoints G) : rationalPoints A.Z × rationalPoints H :=
  B.sectionMap.pair (hz := A.central) x

theorem lift_f (x : rationalPoints A.Z × rationalPoints H) :
    B.lift (A.f x) = x ^ B.n := by
  rw [show A.f x = CoverProduct.multiply A.z i A.central _ x from A.prod x.1 x.2]
  exact B.sectionMap.pair_product (hz := A.central) x

theorem f_lift (x : rationalPoints G) : A.f (B.lift x) = x ^ B.n := by
  rw [show A.f (B.lift x) = CoverProduct.multiply A.z i A.central _ (B.lift x) from
    A.prod _ _]
  exact B.sectionMap.product_pair (hz := A.central) x

theorem lift_one : B.lift 1 = 1 := by simpa only [map_one, one_pow] using B.lift_f 1

theorem lift_pow (x : rationalPoints G) (m : ℕ) : B.lift (x ^ m) = B.lift x ^ m := by
  unfold lift PowerSection.pair
  rw [B.sectionMap.lift_pow B.iso, map_pow]

theorem continuous_lift : Continuous B.lift := by
  have hz := continuous_rationalPointMap F (B.sectionMap.lift ≫ fst A.Z.X H.X)
  have hh := continuous_rationalPointMap F (B.sectionMap.lift ≫ snd A.Z.X H.X)
  change Continuous (fun x : rationalPoints G => ((x ≫ B.sectionMap.lift) ≫ fst A.Z.X H.X,
    (x ≫ B.sectionMap.lift) ≫ snd A.Z.X H.X))
  simp only [Category.assoc]
  exact hz.prodMk hh

theorem lift_unipotent {x : rationalPoints G} (hx : IsTopUnipotent (residueChar F) x) :
    IsTopUnipotent (residueChar F) (B.lift x) := by
  unfold IsTopUnipotent at *
  simpa only [Function.comp_def, B.lift_one, B.lift_pow] using
    (B.continuous_lift.tendsto 1).comp hx

theorem lift_integral {x : rationalPoints G} (hx : IsTopUnipotent (residueChar F) x) :
    (B.lift x).1 ∈ A.O.integralPoints := by
  have h := B.lift_unipotent hx
  unfold IsTopUnipotent at h
  obtain ⟨k,hk⟩ := (h.fst_nhds.eventually
    (A.O.isOpen_integralPoints_localField.eventually_mem A.O.integralPoints.one_mem)).exists
  exact B.center_integral (pow_ne_zero k (residueChar_prime F).ne_zero) hk

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {U : Subgroup (rationalPoints G)}
  (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U)
  (Z₁ : PositiveLevel (residueChar F) A.O.integralPoints)
  (H₁ : PositiveLevel (residueChar F) (U.comap (rationalPoints.map i)))
  (G₁ : PositiveLevel (residueChar F) U)
  (hc : IsCompact (U : Set (rationalPoints G)))
  (hd : IsCompact (U.comap (rationalPoints.map i) : Set (rationalPoints H)))

include B hc hd in
theorem positive_bijOn :
    Set.BijOn (A.compactProduct hu)
      ((Z₁.level.prod H₁.level).subgroupOf
        (A.O.integralPoints.prod (U.comap (rationalPoints.map i))))
      (G₁.level.subgroupOf U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have ht := ((Z₁.prod H₁ x.val).mp hx).2
    refine (G₁.mem (A.f x.val)).mpr ⟨(A.compactProduct hu x).property, ?_⟩
    unfold IsTopUnipotent at *
    simpa only [Function.comp_def, map_one, map_pow] using (A.continuous.tendsto 1).comp ht
  · intro x hx y hy hxy
    have he : A.f x.val = A.f y.val := congrArg Subtype.val hxy
    have hp := congrArg B.lift he
    rw [B.lift_f, B.lift_f] at hp
    apply Subtype.ext
    exact Prod.ext
      ((Z₁.pow_bijOn A.O A.O.isCompact_integralPoints_localField B.coprime).injOn
        hx.1 hy.1 (congrArg Prod.fst hp))
      ((H₁.pow_bijOn N hd B.coprime).injOn hx.2 hy.2 (congrArg Prod.snd hp))
  · intro x hx
    obtain ⟨y,hy,he⟩ := (G₁.pow_bijOn M hc B.coprime).surjOn
      (show x.val ∈ G₁.level from hx)
    have hf : A.f (B.lift y) = x.val := (B.f_lift y).trans he
    have hz := B.lift_integral (G₁.unipotent hy)
    have hi : rationalPoints.map i (B.lift y).2 ∈ U := by
      have hm : A.f ((B.lift y).1, (B.lift y).2) ∈ U := hf.symm ▸ x.property
      rw [A.prod] at hm
      simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem (hu ⟨_,hz,rfl⟩)) hm
    exact ⟨⟨B.lift y,hz,hi⟩, (Z₁.prod H₁ _).mpr
      ⟨⟨hz,hi⟩, B.lift_unipotent (G₁.unipotent hy)⟩, Subtype.ext hf⟩

include B hc hd Z₁ H₁ G₁ in
theorem positive_mass :
    kernelIndexRatio (A.compactProduct hu) =
      (Z₁.order : ℝ≥0) * H₁.order / G₁.order := by
  rw [kernelIndexRatio_of_bijOn _ (B.positive_bijOn hu Z₁ H₁ G₁ hc hd)
    (G₁.finite_order M hc), ← Subgroup.relIndex, product_relIndex, Nat.cast_mul]
  rfl

end Langlands.Endoscopy.Weighted.RationalLie.CoverReduction.PowerData
