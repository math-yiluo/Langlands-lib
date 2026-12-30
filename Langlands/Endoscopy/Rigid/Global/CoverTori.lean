import Langlands.Endoscopy.Rigid.Global.MaximalTorusPair
import Langlands.Endoscopy.Rigid.Global.SimplyConnectedPairing
import Langlands.GroupScheme.NormalQuotientExistenceProof
import Langlands.GroupScheme.Reductive.CentralQuotientReductiveProof
import Langlands.GroupScheme.FppfHomDescent

/-! # The two torus pairs for a simply connected derived cover -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F]

local notation "K" => AlgebraicClosure F

/-- A map respecting the finite subgroups induces a map on the two quotient tori. -/
theorem exists_quotient_torus_map [CharZero F] {T U : TorusObject F} (hT : IsTorusPair T) (hU : IsTorusPair U)
    (f : T.S ⟶ U.S) (k : T.Z ⟶ U.Z) (hf : T.z ≫ CommGroupScheme.groupHom f = k ≫ U.z) :
    ∃ b : T.Sbar ⟶ U.Sbar, T.q ≫ b = f ≫ U.q := by
  let q := CommGroupScheme.groupHom T.q
  let p := CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom U.q
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range T.z) q :=
    (hT K).reductiveObject_valid.isFppfQuotient_of_isAlgClosed
  have hk : kernelι q ≫ p = 0 := by
    apply Grp.hom_ext
    change (kernelι q).hom.hom ≫ p.hom.hom = 1
    have hm : (kernelι q).hom.hom ∈ (SubgroupFunctor.range T.z).carrier _ := by
      rw [← hq.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp hm
    have hz : U.z.hom.hom ≫ (CommGroupScheme.groupHom U.q).hom.hom = 1 :=
      (hU K).reductiveObject_valid.z_comp_q
    rw [← hx, Category.assoc, ← Grp.comp_hom_hom]
    unfold p
    rw [← Category.assoc, hf, Grp.comp_hom_hom, Grp.comp_hom_hom, Category.assoc,
      hz, MonObj.comp_one, MonObj.comp_one]
  have := hq.1
  have := hq.2.1
  have := hq.2.2.1
  obtain ⟨b, hb, _⟩ := FppfHomDescent.existsUnique_hom q p hk
  exact ⟨Additive.ofMul b, congrArg Additive.ofMul hb⟩

namespace CoverDiagram

variable {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)

private theorem closed : IsClosedSubgroup B.derivedCenterInGroup := by
  have := B.derivedCenter_finite
  have := B.derivedCenter_mono
  have := B.cover.isConnectedReductive.isAffineHom
  have := B.cover.isConnectedReductive.smooth
  exact finiteTypeMonomorphism F _ _ B.derivedCenterInGroup

/-- The quotient of the original group by the center of its derived group. -/
def groupQuotient : Σ Q : GroupScheme (Spec (CommRingCat.of F)), {q : G ⟶ Q //
    IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range B.derivedCenterInGroup) q} := by
  have := B.cover.isConnectedReductive.smooth
  exact normalSubgroupQuotientData B.derivedCenterInGroup B.cover.isConnectedReductive.isAffineHom
    inferInstance B.closed (SubgroupFunctor.isNormal_of_le_center
      ((isCentral_iff_range_le_center _).mp B.derivedCenter_central))

/-- The reductive pair `[Z_der → G]` for the image of the rigidifying cocycle. -/
def groupPair : ReductiveObject F :=
  ⟨_, G, B.groupQuotient.1, B.derived, B.sc, B.derivedCenterInGroup,
    B.groupQuotient.2.val, B.d, B.π⟩

theorem groupPair_valid : B.groupPair.IsValid K := by
  obtain ⟨ha, hl, hq⟩ := B.groupQuotient.2.property
  have hg := B.cover.isConnectedReductive
  have hb := centralQuotientReductive F _ _ _ _ hg ha hl
    ((isCentral_iff_range_le_center _).mp B.derivedCenter_central) hq
  exact ⟨hg, hb, B.derivedCenter_mono, B.derivedCenter_central, B.derivedCenter_finite,
    B.cover, ReductiveObject.quotient_points hg hb hq, ReductiveObject.quotient_kernel hq⟩

variable (s : Choice F G)

/-- Keep the prescribed torus and use the specified cover. -/
@[reducible] def withCover : Choice F G :=
  ⟨s.torus, s.inclusion, s.isMaximal, B.derived, B.sc, B.d, B.π, B.cover⟩

/-- Presentation of the original group and its quotient. -/
def groupTori : CompatibleChoices B.groupPair.q := by
  let h := s.exists_torusFactorization (chosenChoice F _ B.groupPair_valid.reductive_bar)
    B.groupPair.q
  exact ⟨s, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- Presentation of the simply connected group and the adjoint group. -/
def scTori : CompatibleChoices B.scPair.q := by
  let hsc := B.scPair_valid K
  let t : Choice F B.sc := ⟨(B.withCover s).scTorus, (B.withCover s).scInclusion,
    (B.withCover s).scInclusion_isMaximalTorus, B.sc, B.sc, 𝟙 _, 𝟙 _, hsc.cover⟩
  let h := t.exists_torusFactorization (chosenChoice F _ hsc.reductive_bar) B.scPair.q
  exact ⟨t, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

abbrev scTorusPair := (B.scTori s).torusPair (B.scPair_valid K)
abbrev groupTorusPair := (B.groupTori s).torusPair B.groupPair_valid

theorem scTorusPair_valid [CharZero F] : IsTorusPair (B.scTorusPair s) :=
  (B.scTori s).torusPair_valid (B.scPair_valid K)

theorem groupTorusPair_valid [CharZero F] : IsTorusPair (B.groupTorusPair s) :=
  (B.groupTori s).torusPair_valid B.groupPair_valid

/-- The preimage projection sends the center inclusion to the derived center inclusion. -/
theorem torus_square : (B.scTorusPair s).z ≫ CommGroupScheme.groupHom (B.withCover s).scToTorus =
    B.centerMap ≫ (B.groupTorusPair s).z := by
  have : Mono s.inclusion.hom.hom.left := s.isMaximal.2.1.mono
  have : Mono s.inclusion.hom.hom := Over.mono_of_mono_left _
  have hi : (B.scTorusPair s).z ≫ (B.withCover s).scInclusion = B.scCenter :=
    (B.scTori s).centerInTorus_comp (B.scPair_valid K)
  have hj : (B.groupTorusPair s).z ≫ s.inclusion = B.derivedCenterInGroup :=
    (B.groupTori s).centerInTorus_comp B.groupPair_valid
  have he : (B.withCover s).scInclusion ≫ B.toGroup =
      CommGroupScheme.groupHom (B.withCover s).scToTorus ≫ s.inclusion :=
    (B.withCover s).scInclusion_comp
  apply Grp.hom_ext
  apply (cancel_mono s.inclusion.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, Category.assoc]
  erw [← he, ← Category.assoc, hi, hj, B.square]

variable [CharZero F]

/-- The map from the adjoint torus to the quotient by the derived center. -/
def quotientTorusMap : (B.scTorusPair s).Sbar ⟶ (B.groupTorusPair s).Sbar :=
  (exists_quotient_torus_map (B.scTorusPair_valid s) (B.groupTorusPair_valid s)
    (B.withCover s).scToTorus B.centerMap (B.torus_square s)).choose

theorem quotientTorusMap_comp : (B.scTorusPair s).q ≫ B.quotientTorusMap s =
    (B.withCover s).scToTorus ≫ (B.groupTorusPair s).q :=
  (exists_quotient_torus_map (B.scTorusPair_valid s) (B.groupTorusPair_valid s)
    (B.withCover s).scToTorus B.centerMap (B.torus_square s)).choose_spec

end CoverDiagram
end Langlands.Endoscopy.Rigid.Global
