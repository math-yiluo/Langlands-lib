import Langlands.Endoscopy.Weighted.CoverQuotientMotion
import Langlands.Endoscopy.Weighted.LieTermTransport

/-! # Compatible actions on the original and covering Lie algebras -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel ENNReal

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MeasureTheory QuotientIntegration MulAction CentralProjection LeviDescentActual
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {p : Space G →ₗ[F] Space H}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

omit [LocallyOfFiniteType H.X.hom] in
/-- Removing the central coordinate does not change the stabilizer in
    the original group, including on rational points. -/
theorem IsCoverLieProjection.fixes (hp : IsCoverLieProjection i M N p)
    (g : rationalPoints G) (Y : Space G) :
    g • Y = Y ↔ g • Lie.targetMapLieHom i F (p Y) = Lie.targetMapLieHom i F (p Y) := by
  let f := Lie.targetMapLieHom i F
  have hz : p (g • (Y - f (p Y))) = 0 := by
    apply (hp.kernel _).mpr
    intro W
    obtain ⟨W, rfl⟩ := (conjugation G g).surjective W
    change ⁅g • (Y - f (p Y)), g • W⁆ = 0
    rw [← smul_lie_rational, hp.central, smul_zero_rational]
  change p (conjugation G g (Y - f (p Y))) = 0 at hz
  rw [map_sub, map_sub, sub_eq_zero] at hz
  have he (z : Space G) : g • z = z ↔ p (g • z) = p z :=
    ⟨fun h => congrArg p h, hp.injOn z (mem_orbit _ _) (mem_orbit_self _)⟩
  rw [he, he (f (p Y)), hp.leftInverse]
  exact iff_of_eq (congrArg (· = p Y) hz)

/-- A simultaneous automorphism respecting the covering homomorphism,
    its differential, the original level and the covering lattice. -/
structure CoverLieMotion (i : H ⟶ G) (M : LocalFieldIntegralModel F G)
    (N : LocalFieldIntegralModel F H) where
  α : rationalPoints G ≃ₜ* rationalPoints G
  β : rationalPoints H ≃ₜ* rationalPoints H
  ψ : Space G ≃ₗ⁅F⁆ Space G
  φ : Space H ≃ₗ⁅F⁆ Space H
  group : ∀ h, α (rationalPoints.map i h) = rationalPoints.map i (β h)
  lie : ∀ X, ψ (Lie.targetMapLieHom i F X) = Lie.targetMapLieHom i F (φ X)
  original : ∀ g Y, ψ (g • Y) = α g • ψ Y
  cover : ∀ h X, φ (h • X) = β h • φ X
  level : ∀ g, α g ∈ M.integralPoints ↔ g ∈ M.integralPoints
  lattice : ∀ X, φ X ∈ RationalLie.lattice N ↔ X ∈ RationalLie.lattice N

namespace CoverLieMotion

variable (B : CoverLieMotion i M N)

omit [LocallyOfFiniteType H.X.hom] in
theorem haar : (groupHaar M).map B.α = groupHaar M := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have : ((groupHaar M).map B.α).IsHaarMeasure := B.α.isHaarMeasure_map (groupHaar M)
  have he := Measure.isMulLeftInvariant_eq_smul ((groupHaar M).map B.α) (groupHaar M)
  have hm := congrArg (fun (dg : Measure (rationalPoints G)) =>
    dg (M.integralPoints : Set (rationalPoints G))) he
  have ha : Measurable B.α := B.α.continuous.measurable
  have ht : B.α ⁻¹' (M.integralPoints : Set (rationalPoints G)) =
      (M.integralPoints : Set (rationalPoints G)) := Set.ext B.level
  simp only [Measure.map_apply ha M.isOpen_integralPoints_localField.measurableSet,
    ht, groupHaar_self, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hm
  have h : Measure.haarScalarFactor ((groupHaar M).map B.α) (groupHaar M) = 1 :=
    ENNReal.coe_eq_one.mp hm.symm
  rw [he, h, one_smul]

variable {X X' : Space H} (b : rationalPoints H) (hb : b • B.φ X = X')

include hb in
def motion : QuotientMotion (stabilizer (rationalPoints H) X)
    (stabilizer (rationalPoints H) X') where
  α := B.β
  l := b
  mem g := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hb, mul_smul, inv_smul_smul, mul_smul,
      ← B.cover]
    exact (MulAction.injective b).eq_iff.trans B.φ.injective.eq_iff

variable (U V : OrbitChart M) (hp : IsCoverLieProjection i M N p)
  (hu : p (U.a⁻¹ • U.Y) = X) (hv : p (V.a⁻¹ • V.Y) = X')

omit [LocallyOfFiniteType H.X.hom] in
private theorem chart_fixes (hp : IsCoverLieProjection i M N p)
    (hu : p (U.a⁻¹ • U.Y) = X) (g : rationalPoints G) :
    g ∈ U.torus ↔ (U.a⁻¹ * g * U.a) • Lie.targetMapLieHom i F X = Lie.targetMapLieHom i F X := by
  rw [← hu, ← hp.fixes, mul_smul, smul_inv_smul, mul_smul, mem_stabilizer_iff]
  exact (MulAction.injective U.a⁻¹).eq_iff.symm

def translate : rationalPoints G := V.a * rationalPoints.map i b * (B.α U.a)⁻¹

include hp hu hv hb in
def originalMotion : QuotientMotion U.torus V.torus where
  α := B.α
  l := B.translate b U V
  mem g := by
    let k := rationalPoints.map i b
    have he : V.a⁻¹ * (B.translate b U V * B.α g * (B.translate b U V)⁻¹) * V.a =
        k * B.α (U.a⁻¹ * g * U.a) * k⁻¹ := by
      unfold translate k
      rw [map_mul, map_mul, map_inv]
      group
    have hx : Lie.targetMapLieHom i F X' = k • B.ψ (Lie.targetMapLieHom i F X) := by
      rw [← hb, B.lie, ← smul_targetMapLieHom]
    rw [chart_fixes V hp hv, chart_fixes U hp hu, he, hx, mul_smul, inv_smul_smul,
      mul_smul, ← B.original]
    exact (MulAction.injective k).eq_iff.trans B.ψ.injective.eq_iff

include hp hu hv hb in
/-- Compatibility on the original charts suffices for equality of the
    normalized covering quotient measures after the motion. -/
theorem preserves (hG : IsConnectedReductive G) (hm : CompactUnit U.m.dh)
    (hm' : CompactUnit V.m.dh)
    {ν : Measure (LeftQuotient (stabilizer (rationalPoints H) X))}
    {ν' : Measure (LeftQuotient (stabilizer (rationalPoints H) X'))}
    (hs : IsStabilizer (rationalPoints.map i) U.torus (stabilizer (rationalPoints H) X) U.a)
    (hs' : IsStabilizer (rationalPoints.map i) V.torus (stabilizer (rationalPoints H) X') V.a)
    (h : NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map i) U.torus
      (stabilizer (rationalPoints H) X) U.a U.m.ν ν)
    (h' : NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map i) V.torus
      (stabilizer (rationalPoints H) X') V.a V.m.ν ν') :
    MeasurePreserving (B.motion b hb).move ν ν' := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  let := rationalPoint_t2Space F H
  let := rationalPoint_locallyCompactSpace F H
  let := rationalPoint_secondCountableTopology F H
  let := haar_right hG (groupHaar M)
  let O := B.originalMotion b hb U V hp hu hv
  have he : MeasurePreserving O.move U.m.ν V.m.ν := O.preserves U.m V.m hm hm' B.haar
  exact O.on_cover (B.motion b hb) hs hs' (inv_mul_cancel_right _ _) B.group
    (continuous_rationalPointMap F i.hom.hom) h h' he

open ActionOrbital

omit [LocallyOfFiniteType G.X.hom] in
include hb in
theorem integral
    {ν : Measure (LeftQuotient (stabilizer (rationalPoints H) X))}
    {ν' : Measure (LeftQuotient (stabilizer (rationalPoints H) X'))}
    (he : MeasurePreserving (B.motion b hb).move ν ν')
    (w : LeftQuotient (stabilizer (rationalPoints H) X) → ℂ)
    (w' : LeftQuotient (stabilizer (rationalPoints H) X') → ℂ)
    (hw : ∀ g, w' (Quotient.mk _ (b * B.β g)) = w (Quotient.mk _ g)) :
    (lieDiscriminantFactor F X' : ℂ) *
        (∫ q, orbitFunction (rationalPoints H) X' (unitTest (RationalLie.lattice N)) q * w' q ∂ν') =
      (lieDiscriminantFactor F X : ℂ) *
        (∫ q, orbitFunction (rationalPoints H) X (unitTest (RationalLie.lattice N)) q * w q ∂ν) := by
  have hd : lieDiscriminant F X' = lieDiscriminant F X := by
    rw [← hb, lieDiscriminant_smul_rational, lieDiscriminant_equiv]
  unfold lieDiscriminantFactor
  rw [hd, ← he.integral_comp (B.motion b hb).move.measurableEmbedding]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ g =>
    simp only [(B.motion b hb).move_mk]
    change unitTest (RationalLie.lattice N) ((b * B.β g)⁻¹ • X') * w' (Quotient.mk _ (b * B.β g)) =
      unitTest (RationalLie.lattice N) (g⁻¹ • X) * w (Quotient.mk _ g)
    rw [hw]
    congr 1
    rw [← hb, mul_inv_rev, mul_smul, inv_smul_smul, ← map_inv, ← B.cover]
    by_cases h : g⁻¹ • X ∈ RationalLie.lattice N
    · simp only [unitTest, Set.indicator_of_mem h, Set.indicator_of_mem ((B.lattice _).mpr h)]
    · simp only [unitTest, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt (B.lattice _).mp h)]

end CoverLieMotion
end Langlands.Endoscopy.Weighted.RationalLie
