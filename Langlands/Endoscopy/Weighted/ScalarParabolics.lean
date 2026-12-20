import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.ParabolicSplitComponentCocharacter
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.CharacterRestrictionRational
import Langlands.GroupScheme.Rational.SplitTorusRationalRank
import Langlands.GroupScheme.Rational.SplitTorusMonomorphism
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Parabolics with a fixed Levi under scalar extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ScalarParabolics

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G M : GroupScheme (Spec (CommRingCat.of k))}
  {A : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The dimension of the space of real heights is the rational character rank. -/
theorem rank_height (hM : IsConnectedReductive M) :
    rationalCharacterRank M = Module.finrank ℝ (rationalCharacters M →+ ℝ) := by
  obtain ⟨_, _⟩ := rationalCharacterLattice k M hM
  rw [rationalCharacterRank, Module.finrank_baseChange,
    (addMonoidHomLequivInt (A := rationalCharacters M) (B := ℝ) ℝ).finrank_eq,
    Module.finrank_linearMap_self]

theorem rank_iso (e : G ≅ M) : rationalCharacterRank G = rationalCharacterRank M := by
  let f : rationalCharacters M ≃+ rationalCharacters G :=
    { (characterRestrict e.hom) with
      invFun := characterRestrict e.inv
      left_inv := fun χ => by
        change characterRestrict e.inv (characterRestrict e.hom χ) = χ
        rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, e.inv_hom_id, characterRestrict_id]
        rfl
      right_inv := fun χ => by
        change characterRestrict e.hom (characterRestrict e.inv χ) = χ
        rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, e.hom_inv_id, characterRestrict_id]
        rfl }
  exact (f.toIntLinearEquiv.baseChange ℤ ℚ _ _).finrank_eq.symm

private theorem full_rank_iso {B : CommGroupScheme (Spec (CommRingCat.of k))}
    (hA : IsSplitTorus A.toGrp) (hB : IsSplitTorus B.toGrp)
    (f : A.toGrp ⟶ B.toGrp) [Mono f.hom.hom] (hr : splitTorusRank A = splitTorusRank B) :
    IsIso f := by
  obtain ⟨I, _, ⟨e⟩⟩ := hA
  obtain ⟨J, _, ⟨d⟩⟩ := hB
  rw [splitTorusRank_eq_card_of_splitting e, splitTorusRank_eq_card_of_splitting d] at hr
  have : IsIso e.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).inv)
  have : IsIso d.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso d).hom)
  let g := e.inv ≫ f ≫ d.hom
  have : Mono g.hom.hom := by
    change Mono (e.inv.hom.hom ≫ f.hom.hom ≫ d.hom.hom.hom)
    infer_instance
  have : IsIso g := splitTorus.isIso_of_mono_of_card_eq I J g hr
  rw [show f = e.hom ≫ g ≫ d.inv by simp [g]]
  infer_instance

local notation "b" => algebraBaseMap k K
local notation "B" => GroupScheme.baseChange (algebraBaseMap k K)

/-- Equal rational character ranks prevent the split centre of the Levi from growing. -/
theorem splitComponent (hM : IsConnectedReductive M) (hM' : IsConnectedReductive ((B).obj M))
    (hr : rationalCharacterRank M = rationalCharacterRank ((B).obj M))
    {a : A.toGrp ⟶ M} (ha : IsSplitComponent a) :
    IsSplitComponent (A := (CommGroupScheme.baseChange b).obj A) ((B).map a) := by
  let A' := (CommGroupScheme.baseChange b).obj A
  have ha' : IsCentralSplitTorus (A := A') ((B).map a) :=
    ⟨⟨ha.1.1.1.baseChange b, ha.1.1.2.baseChange b⟩, ha.1.2.baseChange b⟩
  obtain ⟨T, t, ht⟩ := (splitComponentStatement K ((B).obj M) hM').1
  have hrt : splitTorusRank A' = splitTorusRank T := by
    rw [← rationalCharacterRank_eq_splitTorusRank_of_characterRestriction characterRestriction hM' ht,
      ← hr, rationalCharacterRank_eq_splitTorusRank_of_characterRestriction characterRestriction hM ha]
    obtain ⟨I, _, ⟨e⟩⟩ := ha.1.1.1
    let d : A'.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I :=
      ((B).mapIso e) ≪≫ splitTorus.baseChangeIso b I
    rw [splitTorusRank_eq_card_of_splitting d, splitTorusRank_eq_card_of_splitting e]
  let : IsAffineHom ((B).obj M).X.hom := hM'.isAffineHom
  obtain ⟨f, hf⟩ := ht.exists_factor ha'.1.1 ha'.2
  have : IsClosedImmersion ((B).map a).hom.hom.left := ha'.1.2
  have : Mono ((B).map a).hom.hom := Over.mono_of_mono_left _
  have : Mono f.hom.hom := mono_of_mono_fac (congrArg (fun s => s.hom.hom) hf)
  have : IsIso f := full_rank_iso ha'.1.1 ht.1.1.1 f hrt
  refine ⟨ha', fun U u hu j hj => ?_⟩
  have : IsIso (inv f ≫ j) := ht.2 U u hu _ (by rw [Category.assoc, hj, ← hf, IsIso.inv_hom_id_assoc])
  exact (isIso_comp_left_iff (inv f) j).mp inferInstance

/-- A dynamic presentation of both subgroups using any given split component. -/
theorem presentation (hG : IsConnectedReductive G) {i : M ⟶ G} {F : SubgroupFunctor G}
    (h : IsRationalParabolicWithLevi i F) {a : A.toGrp ⟶ M} (ha : IsSplitComponent a) :
    ∃ ν : cocharacterLattice A, F = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ a ≫ i) ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ a ≫ i)).IsRepresentedBy i := by
  have := hG.isAffineHom
  obtain ⟨P, p, l, hp, hl, rfl, rfl⟩ := h
  obtain ⟨R⟩ := parabolicRootPresentationExistence k G hG P M A p l a hp hl ha
  have := (hl.isClosedSubgroup.comp hp.isClosedSubgroup).mono
  exact ⟨R.splitComponentCocharacter, R.parabolic_eq_splitComponentCocharacter,
    Over.mono_of_mono_left _, R.levi_eq_splitComponentCocharacter⟩

/-- Extension takes parabolics with the specified Levi to parabolics with its pullback. -/
theorem ascent (hG : IsConnectedReductive G) (hG' : IsConnectedReductive ((B).obj G))
    {i : M ⟶ G} {F : SubgroupFunctor G} (h : IsRationalParabolicWithLevi i F) :
    IsRationalParabolicWithLevi ((B).map i) (F.baseChange b) := by
  have hM : IsConnectedReductive M := by
    obtain ⟨_, _, _, _, hl, _⟩ := h
    exact hl.isConnectedReductive
  obtain ⟨_, a, ha⟩ := (splitComponentStatement k M hM).1
  obtain ⟨ν, rfl, hν⟩ := presentation hG h ha
  let d := fixedLeviParabolicModel hG' _ (Dynamic.isRepresentedBy_centralizer_baseChange b _ hν)
  exact ⟨d.P, d.p, d.l, d.parabolic, d.levi, d.comp,
    d.parabolic_rep.2.trans (Dynamic.parabolic_baseChange _ _)⟩

/-- When the Levi character rank stays constant, every parabolic with the extended
Levi is pulled back from the ground field. -/
theorem descent (hG : IsConnectedReductive G) (hG' : IsConnectedReductive ((B).obj G))
    (hM : IsConnectedReductive M) (hr : rationalCharacterRank M = rationalCharacterRank ((B).obj M))
    {i : M ⟶ G} (hi : IsClosedSubgroup i) {F' : SubgroupFunctor ((B).obj G)}
    (h : IsRationalParabolicWithLevi ((B).map i) F') :
    ∃ F, IsRationalParabolicWithLevi i F ∧ F.baseChange b = F' := by
  have hM' : IsConnectedReductive ((B).obj M) := by
    obtain ⟨_, _, _, _, hl, _⟩ := h
    exact hl.isConnectedReductive
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k M hM).1
  obtain ⟨ν', hp, hc⟩ := presentation hG' h (splitComponent hM hM' hr ha)
  obtain ⟨ν, rfl⟩ := (ha.1.1.1.cocharacterLattice_baseChange_bijective b A).2 ν'
  let χ := CommGroupScheme.groupHom ν ≫ a ≫ i
  have he : CommGroupScheme.groupHom (cocharacterLattice.baseChange b A ν) ≫ (B).map a ≫ (B).map i =
      Dynamic.baseChangeCocharacter b χ := by
    rw [cocharacterLattice.groupHom_baseChange_dynamic, ← Functor.map_comp,
      ← Dynamic.baseChangeCocharacter_comp]
  rw [he] at hp hc
  have := hi.mono
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hb : Flat b ∧ Surjective b :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hb.1
  have := hb.2
  have hχ : (Dynamic.centralizer χ).IsRepresentedBy i := by
    have hri : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
    refine ⟨hri.1, SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq b hri
      (Dynamic.Affine.isRepresentedBy_centralizerHom χ) ?_⟩
    rw [SubgroupFunctor.range_baseChange, ← Dynamic.centralizer_baseChange, hc.2]
  let d := fixedLeviParabolicModel hG χ hχ
  exact ⟨Dynamic.parabolic χ, ⟨d.P, d.p, d.l, d.parabolic, d.levi, d.comp, d.parabolic_rep.2⟩,
    (Dynamic.parabolic_baseChange b χ).symm.trans hp.symm⟩

/-- Scalar extension identifies the parabolic images with a specified Levi
whenever its rational character rank is unchanged. -/
def parabolicEquiv (hG : IsConnectedReductive G) (hG' : IsConnectedReductive ((B).obj G))
    (hM : IsConnectedReductive M) (hr : rationalCharacterRank M = rationalCharacterRank ((B).obj M))
    {i : M ⟶ G} (hi : IsClosedSubgroup i) :
    {F // IsRationalParabolicWithLevi i F} ≃ {F' // IsRationalParabolicWithLevi ((B).map i) F'} :=
  Equiv.ofBijective (fun F => ⟨F.val.baseChange b, ascent hG hG' F.property⟩) (by
    constructor
    · rintro ⟨_, P, p, l, hp, _, _, rfl⟩ ⟨_, Q, q, m, hq, _, _, rfl⟩ he
      have hb : Flat b ∧ Surjective b :=
        (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
          (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
      have := hb.1
      have := hb.2
      have := hp.isClosedSubgroup.mono
      have := hq.isClosedSubgroup.mono
      have : Mono p.hom.hom := Over.mono_of_mono_left _
      have : Mono q.hom.hom := Over.mono_of_mono_left _
      exact Subtype.ext (SubgroupFunctor.range_eq_of_baseChange_eq b p q (congrArg Subtype.val he))
    · rintro ⟨F', h⟩
      obtain ⟨F, hF, he⟩ := descent hG hG' hM hr hi h
      exact ⟨⟨F, hF⟩, Subtype.ext he⟩)

end Langlands.Endoscopy.Weighted.ScalarParabolics
