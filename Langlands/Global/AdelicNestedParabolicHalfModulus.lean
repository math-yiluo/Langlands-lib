import Langlands.Global.AdelicNestedParabolicIntrinsicPresentation
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.AdelicParabolicModulusProof
import Langlands.Representation.Aubert.General.SemidirectRestriction

/-! # Half-modulus transitivity for an intrinsic parabolic inside a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Aubert.General

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {I J : StandardIndex F G fam.i fam.ν}

local notation "low" => fam.intrinsicStandardFamily J
local notation "L(" h ")" => fam.intrinsicStandardIndex J I h
local notation "MG" => fam.l J ≫ fam.p J
local notation "GA" => AdelicGroupPoints F G
local notation "A(" H ")" => AdelicGroupPoints F H
local notation "im(" p ")" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (map F _ G p))
local notation "Pₐ" => im(fam.p J)
local notation "Qₐ" => im(fam.p I)
local notation "Mₐ" => im(MG)
local notation "Uₐ" => im(fam.iU J ≫ fam.p J)

private theorem exists_semidirect_parabolicImage :
    ∃ s : IsSemidirectDecomposition Pₐ Mₐ Uₐ, Continuous s.projection := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let eP := rangeEquiv F (fam.p J) (isClosedEmbedding_map F (fam.P J) G (fam.p J)).isEmbedding
  let f : Pₐ →* GA :=
    ((map F (fam.M J) G MG).toMonoidHom.comp (fam.leviProjection J).toMonoidHom).comp eP.symm.toMonoidHom
  have hf : Continuous f :=
    (map F (fam.M J) G MG).continuous.comp ((fam.leviProjection J).continuous.comp eP.symm.continuous)
  have hMP : Mₐ ≤ Pₐ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (map_comp_apply_of_hom (fam.l J) x).symm⟩
  have hUP : Uₐ ≤ Pₐ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (map_comp_apply_of_hom (fam.iU J) x).symm⟩
  have hfM : ∀ q, f q ∈ Mₐ := fun _ => ⟨_, rfl⟩
  have hfid : ∀ m (hm : m ∈ Mₐ), f ⟨m, hMP hm⟩ = m := by
    rintro _ ⟨m, rfl⟩
    have he : eP.symm ⟨_, hMP ⟨m, rfl⟩⟩ = map F (fam.M J) (fam.P J) (fam.l J) m := by
      apply eP.injective
      apply Subtype.ext
      rw [ContinuousMulEquiv.apply_symm_apply, rangeEquiv_apply_coe, ← map_comp_apply_of_hom]
      rfl
    change map F (fam.M J) G MG (fam.leviProjection J (eP.symm ⟨_, hMP ⟨m, rfl⟩⟩)) = _
    rw [he, fam.leviProjection_levi]
    rfl
  have hfker : ∀ q, f q = 1 ↔ (q : GA) ∈ Uₐ := by
    intro q
    obtain ⟨p, rfl⟩ := eP.surjective q
    let hM := (fam.isCompatible J).levi.isClosedSubgroup.comp (fam.isCompatible J).parabolic.isClosedSubgroup
    let : IsClosedImmersion (MG).hom.hom.left := hM
    have hinj := (isClosedEmbedding_map F (fam.M J) G MG).injective
    change map F (fam.M J) G MG (fam.leviProjection J (eP.symm (eP p))) = 1 ↔ _
    rw [ContinuousMulEquiv.symm_apply_apply, ← (map_one (map F (fam.M J) G MG)), hinj.eq_iff]
    have hsplit := fam.isIso_subgroupMultiplication_levi_radical J
    change (p ≫ (leviRetraction (fam.l J) (fam.iU J)
      (fam.isUnipotentRadical J).1.isNormal).hom.hom = 1) ↔ _
    rw [comp_leviRetraction_eq_one_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, map_comp_apply_of_hom (fam.iU J) u⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, (isClosedEmbedding_map F (fam.P J) G (fam.p J)).injective ?_⟩
      change map F _ G (fam.p J) (map F _ _ (fam.iU J) u) = map F _ G (fam.p J) p
      rw [← map_comp_apply_of_hom]
      exact hu
  exact ⟨_, IsSemidirectDecomposition.continuous_of_retraction_projection hMP hUP f hfM hfid hfker hf⟩

/-- The embedding of the intrinsic standard parabolic into the smaller ambient
parabolic carries the product of the intrinsic and outer half moduli. -/
def NestedParabolicHalfModulusStatement : Prop :=
  ∀ h : I ≤ J, ∃ b : (low).P (L(h)) ⟶ fam.P I,
    b ≫ fam.p I = (low).p (L(h)) ≫ MG ∧
    ∀ q : A((low).P (L(h))),
      fam.halfModulus I (map F _ _ b q) =
        fam.halfModulus J (map F _ _ ((low).p (L(h)) ≫ fam.l J) q) * (low).halfModulus (L(h)) q

set_option maxHeartbeats 5000000 in
theorem nestedParabolicHalfModulus : fam.NestedParabolicHalfModulusStatement (I := I) (J := J) := by
  intro h
  let L := L(h)
  let i := (low).p L
  have ht : fam.StandardNestedLeviParabolicStatement I J := fam.standardNestedLeviParabolic I J
  obtain ⟨t⟩ := ht h
  let t' := t.intrinsicPresentation h
  have hrange : SubgroupFunctor.range i = (SubgroupFunctor.range (fam.p I)).comap MG :=
    t'.range_intrinsicParabolic
  let hJ := (fam.isCompatible J).parabolic.isClosedSubgroup
  let hI := (fam.isCompatible I).parabolic.isClosedSubgroup
  let hM := (fam.isCompatible J).levi.isClosedSubgroup.comp hJ
  let hInner := ((low).isCompatible L).parabolic.isClosedSubgroup.comp hM
  let : IsClosedImmersion (fam.p J).hom.hom.left := hJ
  let : IsClosedImmersion (fam.p I).hom.hom.left := hI
  let : IsClosedImmersion (MG).hom.hom.left := hM
  let : IsClosedImmersion (i ≫ MG).hom.hom.left := hInner
  let : Mono (fam.p I).hom.hom := hI.mono_overHom
  have hle : SubgroupFunctor.range (i ≫ MG) ≤ SubgroupFunctor.range (fam.p I) := by
    intro X x hx
    obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hq : q ≫ i.hom.hom ∈ (SubgroupFunctor.range i).carrier X := ⟨q, rfl⟩
    rw [hrange, SubgroupFunctor.mem_comap] at hq
    simpa only [Grp.comp_hom_hom, Category.assoc] using hq
  let b := SubgroupFunctor.rangeFactor (i ≫ MG) (fam.p I) hle
  have hb : b ≫ fam.p I = i ≫ MG := SubgroupFunctor.rangeFactor_comp (i ≫ MG) (fam.p I) hle
  refine ⟨b, hb, ?_⟩
  have hInt : im(i ≫ MG) = Mₐ ⊓ Qₐ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, (map_comp_apply_of_hom i x).symm⟩, ⟨map F _ _ b x, ?_⟩⟩
      change map F _ G (fam.p I) (map F _ _ b x) = map F _ G (i ≫ MG) x
      rw [← map_comp_apply_of_hom, hb]
    · rintro ⟨⟨m, rfl⟩, ⟨q, hq⟩⟩
      have hm : m ∈ (SubgroupFunctor.range i).carrier _ := by
        rw [hrange, SubgroupFunctor.mem_comap]
        exact ⟨q, hq⟩
      obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp hm
      refine ⟨x, ?_⟩
      change map F _ G (i ≫ MG) x = map F _ G MG m
      rw [map_comp_apply_of_hom]
      exact congrArg (map F (fam.M J) G MG) hx
  have hQP : Qₐ ≤ Pₐ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨map F _ _ t.inclusion x, ?_⟩
    change map F _ G (fam.p J) (map F _ _ t.inclusion x) = map F _ G (fam.p I) x
    rw [← map_comp_apply_of_hom, t.inclusion_comp]
  have hUQ : Uₐ ≤ Qₐ := by
    let : Smooth (fam.P J).X.hom := (fam.isCompatible J).parabolic.smooth
    let : IsAffineHom (fam.P J).X.hom := hJ.isAffineHom
    let : ConnectedSpace (fam.P J).X.left := (fam.isCompatible J).levi.connectedSpace
    have hU : SubgroupFunctor.range (fam.iU J) ≤ SubgroupFunctor.range t.inclusion :=
      range_normalUnipotent_le_nestedParabolic (fam.p I) (fam.p J) t.inclusion (fam.iU J)
        (fam.isCompatible I).parabolic hJ t.inclusion_comp (fam.isUnipotentRadical J)
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp (hU _ ⟨u, rfl⟩)
    refine ⟨v, ?_⟩
    change map F _ G (fam.p I) v = map F _ G (fam.iU J ≫ fam.p J) u
    rw [map_comp_apply_of_hom, ← t.inclusion_comp, map_comp_apply_of_hom]
    exact congrArg (map F (fam.P J) G (fam.p J)) hv
  obtain ⟨s, hs⟩ := fam.exists_semidirect_parabolicImage (J := J)
  let s' := s.restrict hQP hUQ
  have hs' : Continuous s'.projection := s.continuous_restrict_projection hQP hUQ hs
  have hPc : IsClosed (Pₐ : Set GA) := isClosed_range_map_of_isClosedSubgroup F (fam.p J) hJ
  have hQc : IsClosed (Qₐ : Set GA) := isClosed_range_map_of_isClosedSubgroup F (fam.p I) hI
  have hMc : IsClosed (Mₐ : Set GA) := isClosed_range_map_of_isClosedSubgroup F MG hM
  have hUc : IsClosed (Uₐ : Set GA) := isClosed_range_map_of_isClosedSubgroup F _ (fam.closedU J)
  let : LocallyCompactSpace Pₐ := hPc.locallyCompactSpace
  let : LocallyCompactSpace Qₐ := hQc.locallyCompactSpace
  let : LocallyCompactSpace Mₐ := hMc.locallyCompactSpace
  let : LocallyCompactSpace Uₐ := hUc.locallyCompactSpace
  let : LocallyCompactSpace (Mₐ ⊓ Qₐ : Subgroup GA) := (hMc.inter hQc).locallyCompactSpace
  let eP := rangeEquiv F (fam.p J) (isClosedEmbedding_map F _ _ (fam.p J)).isEmbedding
  let eQ := rangeEquiv F (fam.p I) (isClosedEmbedding_map F _ _ (fam.p I)).isEmbedding
  let eM := rangeEquiv F MG (isClosedEmbedding_map F _ _ MG).isEmbedding
  let e : A((low).P L) ≃ₜ* (Mₐ ⊓ Qₐ : Subgroup GA) :=
    (rangeEquiv F (i ≫ MG) (isClosedEmbedding_map F _ _ (i ≫ MG)).isEmbedding).trans
      (RepresentedParabolic.subgroupCongrContinuous hInt)
  intro q
  let m := e q
  let m' : Mₐ := ⟨m.val, m.property.1⟩
  have hm' : m' = eM (map F _ _ i q) := by
    apply Subtype.ext
    exact map_comp_apply_of_hom i q
  have hQq : eQ (map F _ _ b q) = ⟨m.val, m.property.2⟩ := by
    apply Subtype.ext
    exact (map_comp_apply_of_hom b q).symm.trans (congrArg (fun x => map F _ G x q) hb)
  have hPq : eP (map F _ _ (i ≫ fam.l J) q) = ⟨m', s.levi_le m'.property⟩ := by
    apply Subtype.ext
    change map F _ G (fam.p J) (map F _ _ (i ≫ fam.l J) q) = map F _ G (i ≫ MG) q
    rw [← map_comp_apply_of_hom, Category.assoc]
  have hmodQ := s'.modularCharacter_levi hs' m
  have hmodP := s.modularCharacter_levi hs m'
  change Measure.modularCharacter (⟨m.val, m.property.2⟩ : Qₐ) =
    Measure.modularCharacter m * _ at hmodQ
  rw [← hQq, modularCharacter_continuousMulEquiv eQ, show m = e q from rfl,
    modularCharacter_continuousMulEquiv e] at hmodQ
  rw [← hPq, modularCharacter_continuousMulEquiv eP, hm', modularCharacter_continuousMulEquiv eM,
    modularCharacter_eq_one_of_isConnectedReductive F _ (fam.isCompatible J).levi.isConnectedReductive,
    one_mul] at hmodP
  have hmod : Measure.modularCharacter (map F _ _ b q) =
      Measure.modularCharacter q * Measure.modularCharacter (map F _ _ (i ≫ fam.l J) q) := by
    exact hmodQ.trans (congrArg (Measure.modularCharacter q * ·) hmodP.symm)
  rw [fam.halfModulus_eq_sqrt_modularCharacter I (fam.isCompatible I).levi.connectedSpace,
    fam.halfModulus_eq_sqrt_modularCharacter J (fam.isCompatible J).levi.connectedSpace,
    (low).halfModulus_eq_sqrt_modularCharacter L ((low).isCompatible L).levi.connectedSpace,
    hmod, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul, mul_comm]

end Langlands.Global.StandardParabolicFamily
