import Langlands.Ngo.Counting.NeutralPicard
import Langlands.Ngo.Nonstandard.TorusVolume
import Langlands.Ngo.Nonstandard.LieDescent
import Langlands.Ngo.Nonstandard.MatchedLieIntegrals

/-! # Descent to paired stable Lie integrals with neutral Picard quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist
universe u v i j y z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace ReductiveLieOrbit.PicardData
attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ actionM PicardPowers.groupC

variable {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] {d : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[F] F J.toGrp}
  (P : PicardData d 𝓙) (D : BoundedTorusModel J)

attribute [local instance] picardCommGroup

local instance neutralPicardGroup : Group (PicardPoints 𝓙 P.Ω) :=
  (picardCommGroup P).toGroup

/-- Identify the kernel on points over the coefficient field. This allows an
arbitrary presentation of the quotient. -/
def Extensions.HasNeutralKernel {P : PicardData d 𝓙} (A : P.Extensions) : Prop :=
  ∀ a : rationalPoints (baseChanged F P.Ω J.toGrp),
    A.powers.q (picardClass 𝓙 P.Ω a) = 1 ↔ a ∈ (D.neutral.baseChangeValued P.Ω).integralPoints

local notation "R" => rationalPoints J.toGrp
local instance neutralDescentTopologicalSpaceR : TopologicalSpace R := rationalPointTopology F J.X
local instance neutralDescentIsTopologicalGroupR : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F J.toGrp

theorem Extensions.HasNeutralKernel.neutral_eq {P : PicardData d 𝓙} {A : P.Extensions}
    (ha : A.HasNeutralKernel D) : (A.neutral : Set R) = (D.neutral.integralPoints : Set R) := by
  ext a
  exact (ha (rationalExtend F P.Ω J.toGrp a)).trans
    (D.neutral.mem_integralPoints_rationalExtend_iff_valued P.Ω a)

variable [GeometricallyConnected 𝓙.group.X.hom] (h : 𝓙.IsSmooth)
  (fixedField : ∀ z, P.ρ z = z → z ∈ Set.range (algebraMap F P.Ω))
  (fixed : ∀ n : ℕ, 0 < n → Finite (FixedKernel (neutralProjection 𝓙 D h P.Ω) (picardAut 𝓙 P.Ω P.ρ P.hρ ^ n)))
  (finite : ∀ n : ℕ, 0 < n → GroupoidCardinality.IsFinite
    (TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ ^ n) (P.τ ^ n) (picardPow_smul (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM n)))

/-- Use the canonical projection of local Picard points for the component map. -/
def neutralExtensions := Extensions.mk (P := P)
  { C := PicardPoints D.neutral P.Ω
    q := neutralProjection 𝓙 D h P.Ω
    fixed := fixed
    finite := finite } fixedField

omit [LocallyOfFiniteType J.X.hom] in
theorem neutralExtensions_hasNeutralKernel :
    (P.neutralExtensions D h fixedField fixed finite).HasNeutralKernel D :=
  neutralProjection_eq_one 𝓙 D h P.Ω

end ReductiveLieOrbit.PicardData

open ReductiveLieOrbit.PicardData
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
  {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
  (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
  {s : ReductiveLieOrbit J.group} {t : ReductiveLieOrbit K.group}
  {𝓙 : IntegralModel ↥𝒪[F] F J.group.toGrp} {𝓚 : IntegralModel ↥𝒪[F] F K.group.toGrp}
  {P : s.PicardData 𝓙} {Q : t.PicardData 𝓚} (X : P.Extensions) (Y : Q.Extensions)
  {I : BoundedTorusModel J.group} {I' : BoundedTorusModel K.group}
  (hx : X.HasNeutralKernel I) (hy : Y.HasNeutralKernel I')
  (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
  (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤)

local instance neutralDescentLeftGroup : Group (PicardPoints 𝓙 P.Ω) := (picardCommGroup P).toGroup
local instance neutralDescentRightGroup : Group (PicardPoints 𝓚 Q.Ω) := (picardCommGroup Q).toGroup
local instance neutralDescentLeftComm : CommGroup (PicardPoints 𝓙 P.Ω) := picardCommGroup P
local instance neutralDescentRightComm : CommGroup (PicardPoints 𝓚 Q.Ω) := picardCommGroup Q
local instance neutralDescentTopologicalSpaceLeft : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
local instance neutralDescentTopologicalSpaceRight : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
local instance neutralDescentMeasurableSpaceLeft : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
local instance neutralDescentMeasurableSpaceRight : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
local instance neutralDescentBorelSpaceLeft : BorelSpace (rationalPoints J.group.toGrp) := ⟨rfl⟩
local instance neutralDescentIsTopologicalGroupLeft : IsTopologicalGroup (rationalPoints J.group.toGrp) :=
  rationalPoint_isTopologicalGroup F J.group.toGrp
local instance neutralDescentLocallyCompactSpaceLeft : LocallyCompactSpace (rationalPoints J.group.toGrp) :=
  rationalPoint_locallyCompactSpace F J.group.toGrp

include hx hy good together paired reg

/-- The degree-one product equality is equivalent to the stable integral identity
for every matching pair. The neutral volumes agree by torus comparison. -/
theorem matchedLieIntegrals_iff_mass_one : MatchedLieIntegrals ψ g h J K s t ↔
    X.powers.mass 1 Nat.one_pos = Y.powers.mass 1 Nat.one_pos := by
  have test (dt : pointMeasure J.group) (du : pointMeasure K.group)
      [dt.IsHaarMeasure] [du.IsHaarMeasure] (hm : CameralHaar ψ g J K dt du) :
      X.powers.mass 1 Nat.one_pos = Y.powers.mass 1 Nat.one_pos ↔ s.orbital dt = t.orbital du := by
    apply X.mass_one_eq_iff dt Y du
    rw [hx.neutral_eq, hy.neutral_eq]
    exact hm.neutral_volume_eq I I' good together paired reg
  refine ⟨?_, fun he dt du _ _ hm => (test dt du hm).mp he⟩
  intro he
  obtain ⟨⟨E⟩, hc⟩ := cameralCharacters ψ g h c J K good together paired reg
  have hp : GoodPrime ψ (ringChar 𝓀[F]) := by
    rw [residueChar_of_fieldPoint (r ≫ f) good.1.1]
    exact good.1
  let dt : pointMeasure J.group := Measure.haar
  have ht : dt.IsHaarMeasure := by unfold dt; infer_instance
  obtain ⟨du, hm, _⟩ := (torusHaar ψ E.left.char E.right.char I.isTorus I'.isTorus hp (hc E)).1 dt ht
  have hu : du.IsHaarMeasure := by
    obtain ⟨_, _, _, _, hmatch⟩ := hm
    exact hmatch.2.1
  exact (test dt du ⟨E, hm⟩).mpr (he dt du ⟨E, hm⟩)

/-- Descend the paired comparison from all sufficiently large extension degrees
using power trace formulas for the two products. -/
theorem matchedLieIntegrals_of_tail {L : Type*} [Field L] (e : L →+* ℂ)
    (hX : X.powers.HasTraces e) (hY : Y.powers.HasTraces e) (n₀ : ℕ)
    (ht : ∀ n (hn : 0 < n), n₀ ≤ n → X.powers.mass n hn = Y.powers.mass n hn) :
    MatchedLieIntegrals ψ g h J K s t :=
  (matchedLieIntegrals_iff_mass_one ψ g h J K X Y hx hy good together paired reg).mpr
    (X.powers.mass_eq_of_tail e Y.powers hX hY n₀ ht 1 Nat.one_pos)

end Langlands.Ngo.Nonstandard
