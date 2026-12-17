import Langlands.Ngo.Nonstandard.CameralCounts
import Langlands.Ngo.Nonstandard.LiePicard

/-! # Reduction of the paired stable Lie integral identity to one count comparison -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme MeasureTheory
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard

open ToralTwist
universe u v i j y z

attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

/-- Equality of the two stable Lie integrals for all matching Haar measures
on the specified cameral stabilizers. -/
def MatchedLieIntegrals {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
    (s : ReductiveLieOrbit J.group) (t : ReductiveLieOrbit K.group) : Prop :=
  letI : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
  letI : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
  letI : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
  letI : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
  ∀ (dt : pointMeasure J.group) (du : pointMeasure K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
    CameralHaar ψ g J K dt du → s.orbital dt = t.orbital du

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
  (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
  {s : ReductiveLieOrbit J.group} {t : ReductiveLieOrbit K.group}
  {𝓙 : IntegralModel ↥𝒪[F] F J.group.toGrp} {𝓚 : IntegralModel ↥𝒪[F] F K.group.toGrp}
  (P : s.PicardData 𝓙) (Q : t.PicardData 𝓚)

local instance matchedLieIntegralsTopologicalSpaceLeft : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
local instance matchedLieIntegralsTopologicalSpaceRight : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
local instance matchedLieIntegralsMeasurableSpaceLeft : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
local instance matchedLieIntegralsMeasurableSpaceRight : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
local instance matchedLieIntegralsBorelSpaceLeft : BorelSpace (rationalPoints J.group.toGrp) := ⟨rfl⟩
local instance matchedLieIntegralsIsTopologicalGroupLeft : IsTopologicalGroup (rationalPoints J.group.toGrp) :=
  rationalPoint_isTopologicalGroup F J.group.toGrp
local instance matchedLieIntegralsLocallyCompactSpaceLeft : LocallyCompactSpace (rationalPoints J.group.toGrp) :=
  rationalPoint_locallyCompactSpace F J.group.toGrp

variable (compat : CameralHaarStatement ψ g h c J K)
  (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
  (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤)

include compat good together paired reg

/-- A single matched pair of measures suffices to test the count comparison. -/
theorem cameralCountComparison_iff_lie (dt : pointMeasure J.group) (du : pointMeasure K.group)
    [dt.IsHaarMeasure] [du.IsHaarMeasure] (hm : CameralHaar ψ g J K dt du) :
    CameralCountComparison ψ g J K 𝓙 𝓚 P.count Q.count ↔ s.orbital dt = t.orbital du := by
  constructor
  · rintro ⟨E, n, p, hn, hp, he⟩
    have hmatch := ((compat good together paired reg).2.2 E dt du).2 n p hn hp
    exact (P.balanced_iff dt Q du p (hmatch.mp hm)).mp he
  · intro he
    obtain ⟨E, n, p, hn, hp, hmatch⟩ := hm
    exact ⟨E, n, p, hn, hp, (P.balanced_iff dt Q du p hmatch).mpr he⟩

/-- The count relation contains no measure choices. It tests the stable integral
identity simultaneously for every matched pair. -/
theorem matchedLieIntegrals_iff :
    MatchedLieIntegrals ψ g h J K s t ↔ CameralCountComparison ψ g J K 𝓙 𝓚 P.count Q.count := by
  constructor
  · intro he
    let dt : pointMeasure J.group := Measure.haar
    have ht : dt.IsHaarMeasure := by unfold dt; infer_instance
    obtain ⟨du, hm, _⟩ := (compat good together paired reg).1 dt ht
    have hu : du.IsHaarMeasure := by
      obtain ⟨_, _, _, _, _, hmatch⟩ := hm
      exact hmatch.2.1
    exact (cameralCountComparison_iff_lie ψ g h J K P Q compat good together paired reg
      dt du hm).mpr (he dt du hm)
  · intro hc dt du _ _ hm
    exact (cameralCountComparison_iff_lie ψ g h J K P Q compat good together paired reg
      dt du hm).mp hc

include P Q in
theorem matchedLieIntegrals_iff_one (dt : pointMeasure J.group) (du : pointMeasure K.group)
    [dt.IsHaarMeasure] [du.IsHaarMeasure] (hm : CameralHaar ψ g J K dt du) :
    MatchedLieIntegrals ψ g h J K s t ↔ s.orbital dt = t.orbital du :=
  (matchedLieIntegrals_iff ψ g h J K P Q compat good together paired reg).trans
    (cameralCountComparison_iff_lie ψ g h J K P Q compat good together paired reg dt du hm)

theorem cameralCountComparison_change_model
    {𝓙' : IntegralModel ↥𝒪[F] F J.group.toGrp} {𝓚' : IntegralModel ↥𝒪[F] F K.group.toGrp}
    (P' : s.PicardData 𝓙') (Q' : t.PicardData 𝓚') :
    CameralCountComparison ψ g J K 𝓙 𝓚 P.count Q.count ↔
      CameralCountComparison ψ g J K 𝓙' 𝓚' P'.count Q'.count :=
  (matchedLieIntegrals_iff ψ g h J K P Q compat good together paired reg).symm.trans
    (matchedLieIntegrals_iff ψ g h J K P' Q' compat good together paired reg)

end Langlands.Ngo.Nonstandard
