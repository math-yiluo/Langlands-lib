import Langlands.GroupScheme.IntegralModel.TorusNeutral
import Langlands.Ngo.Nonstandard.NeutralVolume
import Langlands.Ngo.Nonstandard.TorusHaarProof
import Langlands.Ngo.Nonstandard.CameralCharactersProof

/-! # Neutral volumes of paired tori -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard
open IntegralModel ToralTwist
universe u v i j y z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Tori
variable {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : BoundedTorusModel T) (E : BoundedTorusModel U)

/-- Extend both maps of a prime-to-residue-characteristic comparison to
neutral models by functoriality of the bounded models. -/
def neutralPowerComparison (f : T ⟶ U) (g : U ⟶ T) {n : ℕ}
    (hn : (ringChar 𝓀[F]).Coprime n) (hfg : f ≫ g = n • 𝟙 T) (hgf : g ≫ f = n • 𝟙 U) :
    PowerComparison D.neutral E.neutral f where
  q := g
  n := n
  unit := mt (ringChar.spec 𝓀[F] n).mp ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mp hn)
  pq := hfg
  qp := hgf
  forward := D.neutralMap E (CommGroupScheme.groupHom f)
  backward := E.neutralMap D (CommGroupScheme.groupHom g)

variable [IsAffine T.X.left] [IsAffine U.X.left]
local notation "R" => rationalPoints T.toGrp
local notation "S" => rationalPoints U.toGrp
local instance torusVolumeTopologicalSpaceR : TopologicalSpace R := rationalPointTopology F T.X
local instance torusVolumeMeasurableSpaceR : MeasurableSpace R := borel _
local instance torusVolumeTopologicalSpaceS : TopologicalSpace S := rationalPointTopology F U.X
local instance torusVolumeMeasurableSpaceS : MeasurableSpace S := borel _

/-- The neutral subgroups have equal volume for any compatible measures. -/
theorem PairedHaar.neutral_volume_eq {A B : BasedDatum} {ψ : Isogeny A B}
    {e : A.X ≃ₗ[ℤ] geometricCharacters T} {d : B.X ≃ₗ[ℤ] geometricCharacters U}
    {dt : pointMeasure T} {du : pointMeasure U} (hm : PairedHaar ψ e d dt du)
    (hp : GoodPrime ψ (ringChar 𝓀[F])) (hc : CompatibleTori ψ e d) :
    dt (D.neutral.integralPoints : Set R) = du (E.neutral.integralPoints : Set S) := by
  have : LocallyOfFiniteType T.X.hom := D.isTorus.isMultiplicativeType.locallyOfFiniteType
  have : LocallyOfFiniteType U.X.hom := E.isTorus.isMultiplicativeType.locallyOfFiniteType
  have := D.connected
  have := E.connected
  obtain ⟨n, f, g, hn, hf, _, hfg, hgf⟩ :=
    torusRealization ψ (ringChar 𝓀[F]) e d D.isTorus E.isTorus hp hc
  have hmatch := ((torusHaar ψ e d D.isTorus E.isTorus hp hc).2.2 n f hn hf dt du).mp hm
  exact volume_eq_of_powerComparison (neutralPowerComparison D E f g (hn.pow_right 2) hfg hgf)
    D.neutral_smooth E.neutral_smooth dt du hmatch

open TopologicalSpace MeasureTheory.Measure

/-- One can test compatibility on the neutral subgroups even when the isogeny
has a nontrivial kernel there. -/
theorem pairedHaar_iff_neutral_volume_eq {A B : BasedDatum} {ψ : Isogeny A B}
    {e : A.X ≃ₗ[ℤ] geometricCharacters T} {d : B.X ≃ₗ[ℤ] geometricCharacters U}
    (hp : GoodPrime ψ (ringChar 𝓀[F])) (hc : CompatibleTori ψ e d)
    (dt : pointMeasure T) (du : pointMeasure U) [dt.IsHaarMeasure] [du.IsHaarMeasure] :
    PairedHaar ψ e d dt du ↔
      dt (D.neutral.integralPoints : Set R) = du (E.neutral.integralPoints : Set S) := by
  refine ⟨fun hm => hm.neutral_volume_eq D E hp hc, ?_⟩
  intro hv
  have : Smooth U.toGrp.X.hom := E.isTorus.smooth
  let : BorelSpace S := ⟨rfl⟩
  let : IsTopologicalGroup S := rationalPoint_isTopologicalGroup F U.toGrp
  let : T2Space S := rationalPoint_t2Space F U.toGrp
  let : LocallyCompactSpace S := rationalPoint_locallyCompactSpace F U.toGrp
  let : SecondCountableTopology S := rationalPoint_secondCountableTopology F U.toGrp
  obtain ⟨du', hm, _⟩ := (torusHaar ψ e d D.isTorus E.isTorus hp hc).1 dt inferInstance
  have : du'.IsHaarMeasure := by
    obtain ⟨_, _, _, _, h⟩ := hm
    exact h.2.1
  let L : PositiveCompacts S :=
    ⟨⟨E.neutral.integralPoints, E.neutral.isCompact_integralPoints_localField⟩, by
      rw [E.neutral.isOpen_integralPoints_localField.interior_eq]
      exact ⟨1, E.neutral.integralPoints.one_mem⟩⟩
  have he : du L = du' L := hv.symm.trans (hm.neutral_volume_eq D E hp hc)
  have h : du = du' := by rw [haarMeasure_unique du L, haarMeasure_unique du' L, he]
  exact h.symm ▸ hm

end Tori

attribute [local instance] cameral_isAffine

/-- For paired regular parameters the simultaneous chart witnessing Haar
compatibility already gives all the data needed for equal neutral volumes. -/
theorem CameralHaar.neutral_volume_eq {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    {ψ : Isogeny A B} {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    {g : M.space.bundle ≅ N.space.bundle} {h : M.base.bundle ≅ N.base.bundle}
    {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
    {J : CameralTorus W c} {K : CameralTorus V (c ≫ h.hom)}
    {mu : pointMeasure J.group} {nu : pointMeasure K.group}
    (hm : CameralHaar ψ g J K mu nu) (P : BoundedTorusModel J.group) (Q : BoundedTorusModel K.group)
    (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
    (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤) :
    mu (P.neutral.integralPoints : Set (rationalPoints J.group.toGrp)) =
      nu (Q.neutral.integralPoints : Set (rationalPoints K.group.toGrp)) := by
  obtain ⟨E, he⟩ := hm
  have hc := (cameralCharacters ψ g h c J K good together paired reg).2 E
  have hp : GoodPrime ψ (ringChar 𝓀[F]) := by
    rw [residueChar_of_fieldPoint (r ≫ f) good.1.1]
    exact good.1
  exact he.neutral_volume_eq P Q hp hc

/-- Characterize matching using only the neutral volumes of the two tori. -/
theorem cameralHaar_iff_neutral_volume_eq {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    {ψ : Isogeny A B} {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    {g : M.space.bundle ≅ N.space.bundle} {h : M.base.bundle ≅ N.base.bundle}
    {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
    {J : CameralTorus W c} {K : CameralTorus V (c ≫ h.hom)}
    {mu : pointMeasure J.group} {nu : pointMeasure K.group}
    (P : BoundedTorusModel J.group) (Q : BoundedTorusModel K.group)
    (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
    (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤) :
    letI : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
    letI : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
    letI : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
    letI : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
    mu.IsHaarMeasure → nu.IsHaarMeasure → (CameralHaar ψ g J K mu nu ↔
    mu (P.neutral.integralPoints : Set (rationalPoints J.group.toGrp)) =
      nu (Q.neutral.integralPoints : Set (rationalPoints K.group.toGrp))) := by
  let : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
  let : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
  let : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
  let : MeasurableSpace (rationalPoints K.group.toGrp) := borel _
  intro hmu hnu
  refine ⟨fun hm => hm.neutral_volume_eq P Q good together paired reg, ?_⟩
  intro hv
  obtain ⟨⟨E⟩, hc⟩ := cameralCharacters ψ g h c J K good together paired reg
  have hp : GoodPrime ψ (ringChar 𝓀[F]) := by
    rw [residueChar_of_fieldPoint (r ≫ f) good.1.1]
    exact good.1
  exact ⟨E, (pairedHaar_iff_neutral_volume_eq P Q hp (hc E) mu nu).mpr hv⟩

end Langlands.Ngo.Nonstandard
