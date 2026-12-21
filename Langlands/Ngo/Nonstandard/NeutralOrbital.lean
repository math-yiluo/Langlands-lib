import Langlands.Ngo.Nonstandard.OrbitalScaling
import Langlands.Ngo.Nonstandard.TorusVolume
import Langlands.Ngo.Nonstandard.MatchedLieIntegrals

/-! # Testing the paired Lie identity at neutral volume one -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open AlgebraicGeometry CategoryTheory MeasureTheory TopologicalSpace
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel NNReal

namespace Langlands.Ngo.Nonstandard
open IntegralModel ToralTwist MeasureTheory.Measure
universe u v i j y z

section Normalization
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (.of F))}
  [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] (I : BoundedTorusModel T)
local notation "R" => rationalPoints T.toGrp
private local instance : TopologicalSpace R := rationalPointTopology F T.X
private local instance : MeasurableSpace R := borel _
private local instance : BorelSpace R := ⟨rfl⟩
private local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F T.toGrp

private def neutralCompact : PositiveCompacts R :=
  ⟨⟨I.neutral.integralPoints, I.neutral.isCompact_integralPoints_localField⟩, by
    rw [I.neutral.isOpen_integralPoints_localField.interior_eq]
    exact ⟨1, I.neutral.integralPoints.one_mem⟩⟩

/-- Haar measure giving volume one to the neutral integral subgroup. -/
def neutralHaar : pointMeasure T := haarMeasure (neutralCompact I)

theorem neutralHaar_isHaar : (neutralHaar I).IsHaarMeasure :=
  isHaarMeasure_haarMeasure (neutralCompact I)

theorem neutralHaar_volume : neutralHaar I (I.neutral.integralPoints : Set R) = 1 :=
  haarMeasure_self (K₀ := neutralCompact I)

/-- Stable Lie integral with the centralizer normalized on the neutral model. -/
def neutralOrbital (d : ReductiveLieOrbit T) : ℂ :=
  letI := neutralHaar_isHaar I
  d.orbital (neutralHaar I)

/-- Conversion from neutral volume one to any centralizer Haar measure. -/
theorem orbital_eq_inv_smul_neutral (d : ReductiveLieOrbit T) (dt : pointMeasure T)
    [dt.IsHaarMeasure] :
    d.orbital dt = (dt (I.neutral.integralPoints : Set R)).toNNReal⁻¹ • neutralOrbital I d := by
  let := rationalPoint_locallyCompactSpace F T.toGrp
  let := rationalPoint_secondCountableTopology F T.toGrp
  let := neutralHaar_isHaar I
  let b := dt (neutralCompact I)
  have hfin : b ≠ ⊤ := (neutralCompact I).isCompact.measure_ne_top
  have hpos : b ≠ 0 := (measure_pos_of_nonempty_interior dt (neutralCompact I).interior_nonempty).ne'
  have hb : b.toNNReal ≠ 0 := (ENNReal.toNNReal_pos hpos hfin).ne'
  have h : dt = b.toNNReal • neutralHaar I := by
    change dt = (b.toNNReal : ENNReal) • neutralHaar I
    rw [ENNReal.coe_toNNReal hfin]
    exact haarMeasure_unique dt (neutralCompact I)
  change d.orbital dt = b.toNNReal⁻¹ • d.orbital (neutralHaar I)
  rw [← d.orbital_smul (neutralHaar I) dt h, smul_smul, inv_mul_cancel₀ hb, one_smul]

end Normalization

attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

/-- For any choices of bounded models, the single neutral normalization tests
all compatible centralizer measures, independently of any mass formula. -/
theorem matchedLieIntegrals_iff_neutral
  {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
  (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
  (s : ReductiveLieOrbit J.group) (t : ReductiveLieOrbit K.group)
  (I : BoundedTorusModel J.group) (I' : BoundedTorusModel K.group)
  (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
  (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤) :
  MatchedLieIntegrals ψ g h J K s t ↔ neutralOrbital I s = neutralOrbital I' t := by
  let : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
  let : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
  let : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
  let : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
  constructor
  · intro hm
    let := neutralHaar_isHaar I
    let := neutralHaar_isHaar I'
    apply hm (neutralHaar I) (neutralHaar I')
    exact (cameralHaar_iff_neutral_volume_eq I I' good together paired reg
      (neutralHaar_isHaar I) (neutralHaar_isHaar I')).2
      ((neutralHaar_volume I).trans (neutralHaar_volume I').symm)
  · intro he dt du _ _ hm
    rw [orbital_eq_inv_smul_neutral I s dt, orbital_eq_inv_smul_neutral I' t du,
      hm.neutral_volume_eq I I' good together paired reg, he]

end Langlands.Ngo.Nonstandard
