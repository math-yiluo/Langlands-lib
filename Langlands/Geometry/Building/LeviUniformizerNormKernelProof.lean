import Langlands.Geometry.Building.LeviUniformizerNormKernelStatement
import Langlands.Geometry.Building.StandardLeviStrictUniformizerProof
import Langlands.BruhatTits.Cartan.RenardLeviCones
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationCentralFactor
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.ParabolicSplitComponentCocharacter
import Langlands.GroupScheme.Rational.ProperParabolicRestrictedRoot
import Langlands.Representation.Plancherel.RationalCentralQuotient
import Langlands.Representation.Plancherel.SplitComponentKernelProof
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.GroupTheory.OrderOfElement

/-! # Finiteness of the Levi uniformizer quotient and a strict norm-kernel point -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.Cartan.RenardLeviCones Langlands.Plancherel
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.CocharacterUniformizer

/-- Renard V.3.25 for the specified actual split components of a proper rational
parabolic and its ambient group. -/
theorem leviUniformizerNormKernel : LeviUniformizerNormKernelStatement.{u} := by
  intro F _ _ _ _ G hG P M A B p l a b hp hproper hl ha hb
  let := hG.isAffineHom
  let := hG.smooth
  let := hl.isConnectedReductive.isAffineHom
  obtain ⟨r⟩ := parabolicRootPresentationExistence F G hG P M A p l a hp hl ha
  have hB : IsSplitTorus B.toGrp := hb.1.1.1
  have hbCentral := hb.isCentralSplitTorus.isCentral
  obtain ⟨j, hj⟩ := r.exists_levi_factor_of_isCentral hbCentral
  have hclosed := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have hjCentral : IsCentral j :=
    IsCentral.of_comp hclosed.mono_overHom (hj ▸ hbCentral)
  obtain ⟨g, hg⟩ := ha.exists_factor hB hjCentral
  let f : B ⟶ A := Additive.ofMul g
  have hf : CommGroupScheme.groupHom f ≫ a ≫ l ≫ p = b := by
    change g ≫ a ≫ l ≫ p = b
    rw [← Category.assoc, hg, hj]
  refine ⟨f, hf, ?_⟩
  let i := rationalPoints.map (CommGroupScheme.groupHom f)
  let C := CA F A
  let D := (CA F B).map i
  let m := rationalPoints.map (a ≫ l ≫ p)
  let N := (rationalCommonNormKernel G).comap m
  let H := (rationalPoints.map b).range
  let := H.normal_of_le_center hbCentral.range_le_center
  let Q := rationalCommonNormKernel G ⊔ H
  let K := D ⊔ (C ⊓ N)
  have hcomp (y : rationalPoints B.toGrp) : m (i y) = rationalPoints.map b y := by
    rw [← hf]
    simp only [i, m, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hi : Function.Injective i := by
    let := hb.1.1.2.mono_overHom
    intro x y h
    apply (cancel_mono b.hom.hom).mp
    rw [← rationalPoints.map_apply, ← rationalPoints.map_apply, ← hcomp, ← hcomp, h]
  have hpositive (s : ParabolicRootPresentation p l a)
      {α : characterLattice s.data.T} (hα : α ∈ simpleRelativeRoots s.data.i s.data.ν)
      (hαJ : α ∉ s.data.J) :
      0 < characterOrder A (s.data.f ≫ α)
        (latticeSection F A (Multiplicative.ofAdd s.splitComponentCocharacter)) := by
    rw [characterOrder, rationalCharacterValuation_latticeSection,
      RelativeRoot.latticePairing_restrict_cocharacterMapInt]
    exact s.isStandard_splitComponentCocharacter.2.2 α hα hαJ
  have hzero (s : ParabolicRootPresentation p l a)
      {α : characterLattice s.data.T} (hα : α ∈ simpleRelativeRoots s.data.i s.data.ν)
      (y : rationalPoints B.toGrp) : characterOrder A (s.data.f ≫ α) (i y) = 0 := by
    have hcentral : IsCentral (CommGroupScheme.groupHom (f ≫ s.data.f) ≫ s.data.i) := by
      change IsCentral ((CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom s.data.f) ≫ s.data.i)
      rw [Category.assoc, s.isCompatible.factor_comp, hf]
      exact hbCentral
    have htrivial := root_restrict_eq_zero_of_isCentral s.data.i (f ≫ s.data.f)
      hB hcentral hα.1.1
    rw [characterOrder]
    change (rationalCharacterValuation A.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom f) y)).toAdd _ = 0
    rw [← rationalCharacterValuation_characterRestrict]
    change characterOrder B (f ≫ (s.data.f ≫ α)) y = 0
    rw [← Category.assoc, htrivial]
    simp only [characterOrder, map_zero]
  have hnotsurj : ¬ Function.Surjective i := by
    intro hsurj
    have hpNotIso : ¬ IsIso p := fun h => hproper
      (SubgroupFunctor.range_eq_top_of_isIso p)
    obtain ⟨β, hβ⟩ := r.restrictedRoots_nonempty_of_not_isIso hG hpNotIso
    obtain ⟨α, hα, hαJ, _⟩ := r.mem_restrictedRoots.mp hβ
    obtain ⟨y, hy⟩ := hsurj (latticeSection F A (Multiplicative.ofAdd r.splitComponentCocharacter))
    exact (ne_of_gt (hpositive r hα hαJ)) (hy ▸ hzero r hα y)
  have hDC : D ≤ C := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd (RealTorusSpace.cocharacterMapInt f c.toAdd),
      (map_latticeSection f c.toAdd).symm⟩
  have hdisjoint : Disjoint D N := by
    apply Subgroup.disjoint_def.mpr
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ hc
    change m (i (latticeSection F B c)) ∈ rationalCommonNormKernel G at hc
    rw [hcomp] at hc
    change latticeSection F B c ∈ (rationalCommonNormKernel G).comap (rationalPoints.map b) at hc
    rw [RenardCartan.splitComponentKernel F G hG B b hb] at hc
    obtain ⟨z, _, hz⟩ := (isUniformizerLatticeSection F B hB).2.2 1
    have hc' : 1 * (latticeSection F B c)⁻¹ ∈ rationalCommonNormKernel B.toGrp := by
      rw [one_mul]
      exact (rationalCommonNormKernel B.toGrp).inv_mem hc
    have h1 : 1 * (latticeSection F B 1)⁻¹ ∈ rationalCommonNormKernel B.toGrp := by
      simp
    rw [(hz c hc').trans (hz 1 h1).symm, map_one, map_one]
  let v := rationalCharacterValuation G
  have hmap : D.map (v.comp m) = H.map v := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
      exact ⟨rationalPoints.map b y, ⟨y, rfl⟩, by
        change v (rationalPoints.map b y) = v (m (i y))
        rw [hcomp]⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := RenardCartan.exists_rationalCharacterValuation_map_eq b hB y
      refine ⟨i (latticeSection F B (Multiplicative.ofAdd c)), ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
      change v (m (i _)) = _
      rwa [hcomp]
  have hvker : v.ker = rationalCommonNormKernel G := rationalCharacterValuation_ker G
  have hQ : (H.map v).comap v = Q := by
    rw [Subgroup.comap_map_eq, hvker, sup_comm]
  have hcomap : Q.comap m = D ⊔ N := by
    rw [← hQ, Subgroup.comap_comap, ← hmap, Subgroup.comap_map_eq, ← MonoidHom.comap_ker, hvker]
  have hK : C ⊓ Q.comap m = K := by
    rw [hcomap, inf_comm, sup_inf_assoc_of_le N hDC, inf_comm N C]
  let φ := (QuotientGroup.mk' Q).comp (m.comp C.subtype)
  have hker : φ.ker = K.subgroupOf C := by
    change ((QuotientGroup.mk' Q).comp (m.comp C.subtype)).ker = K.subgroupOf C
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← Subgroup.comap_comap, Subgroup.comap_subtype,
      ← hK, Subgroup.inf_subgroupOf_left]
  let e := QuotientGroup.quotientMulEquivOfEq hker.symm
  let q := (QuotientGroup.kerLift φ).comp e.toMonoidHom
  have hq : Function.Injective q := (QuotientGroup.kerLift_injective φ).comp e.injective
  let : Finite (rationalPoints G ⧸ Q) := finite_rationalCentralQuotient b hbCentral
    (RenardCartan.finiteIndex_splitValuationImage_of_injective hG b hb
      (characterRestriction F G hG B b hb).1)
  let hfinite : Finite (C ⧸ K.subgroupOf C) := Finite.of_injective q hq
  refine ⟨hi, hnotsurj, hDC, hdisjoint, hK, ⟨q, hq, fun _ => rfl⟩, hfinite, ?_⟩
  intro s
  let t : C := ⟨latticeSection F A (Multiplicative.ofAdd s.splitComponentCocharacter), ⟨_, rfl⟩⟩
  let n := (K.subgroupOf C).index
  have hn : 0 < n := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hpow := (K.subgroupOf C).pow_index_mem t
  change (t : rationalPoints A.toGrp) ^ n ∈ D ⊔ (C ⊓ N) at hpow
  obtain ⟨d, hd, x, hx, hdx⟩ := Subgroup.mem_sup_of_normal_right.mp hpow
  refine ⟨x, ⟨hx.1, ?_⟩, hx.2⟩
  rintro _ ⟨α, ⟨hα, hαJ⟩, rfl⟩
  apply (characterNorm_lt_one_iff A _ _).mpr
  obtain ⟨y, _, rfl⟩ := hd
  have horder : characterOrder A (s.data.f ≫ α) ((t : rationalPoints A.toGrp) ^ n) =
      (n : ℤ) * characterOrder A (s.data.f ≫ α) t := by
    simp only [characterOrder, map_pow, toAdd_pow, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  have ht : 0 < characterOrder A (s.data.f ≫ α) ((t : rationalPoints A.toGrp) ^ n) := by
    rw [horder]
    exact mul_pos (by exact_mod_cast hn) (hpositive s hα hαJ)
  rwa [← hdx, characterOrder_mul, hzero s hα y, zero_add] at ht

end Langlands.GroupScheme.CocharacterUniformizer
