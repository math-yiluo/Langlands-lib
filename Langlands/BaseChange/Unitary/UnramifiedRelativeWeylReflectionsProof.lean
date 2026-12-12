import Langlands.BaseChange.Unitary.RationalRelativeWeylCoordinates
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflections
import Langlands.GroupScheme.Dynamic.RootSystemDeterminantRestriction
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedWeyl
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.RelativeTitsCoxeterReduction
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof

/-! # Generation and root multiplicities for the relative Weyl group -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRootSystem
open Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
variable {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

include D in
private theorem coordinateAction_injective : Function.Injective R.action := by
  intro w v hwv
  apply (MulEquiv.symm D.relativeWeylEquiv).injective
  apply inv_injective
  apply D.isSplitTorus_split.relativeWeylCharacterAction_injective D.splitInclusion
  apply LinearEquiv.ext
  intro α
  apply D.characterCoordinates.injective
  apply AddMonoidHom.ext
  intro τ
  simp only [D.characterCoordinates_weyl_apply, D.relativeWeylEquiv.apply_symm_apply, hwv]

private theorem coordinateReflection_formula (i : Fin R.count) (χ : characterLattice D.split) :
    relativeWeylCharacterAction D.splitInclusion (D.relativeWeylEquiv.symm (R.reflection i))⁻¹ χ =
      χ - latticePairing D.split χ (D.lattice.symm (R.coroot i)) • D.positiveRoots i := by
  apply D.characterCoordinates.injective
  apply AddMonoidHom.ext
  intro τ
  rw [D.characterCoordinates_weyl_apply, D.relativeWeylEquiv.apply_symm_apply, R.reflection_action]
  let cc := D.characterCoordinates.toAddMonoidHom
  let m := latticePairing D.split χ (D.lattice.symm (R.coroot i))
  change cc χ (τ - R.root i τ • R.coroot i) = cc (χ - m • D.positiveRoots i) τ
  rw [map_sub (cc χ), map_zsmul (cc χ), map_sub cc, map_zsmul cc,
    AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply]
  change cc χ τ - R.root i τ • m = cc χ τ - m • D.characterCoordinates (D.positiveRoots i) τ
  rw [D.characterCoordinates_positiveRoots, zsmul_eq_mul, zsmul_eq_mul]
  change cc χ τ - R.root i τ * m = cc χ τ - m * R.root i τ
  rw [mul_comm (R.root i τ)]

private theorem isRelativeReflection_of_integral_formula
    (α : characterLattice D.split) (hα : α ∈ relativeRoots D.splitInclusion)
    (ν : cocharacterLattice D.split) (hpair : latticePairing D.split α ν = 2)
    (w : relativeWeylGroup D.splitInclusion)
    (ha : ∀ χ, relativeWeylCharacterAction D.splitInclusion w χ =
      χ - latticePairing D.split χ ν • α) :
    IsRelativeReflection D.splitInclusion α w := by
  let a := D.splitInclusion
  let f := corootFunctional a ν
  have hf : f (rootVector a ⟨α, hα⟩) = 2 := by
    change corootFunctional a ν (rootVector a ⟨α, hα⟩) = 2
    rw [corootFunctional_rootVector]
    change (latticePairing D.split α ν : ℚ) = 2
    rw [hpair]
    norm_num
  refine ⟨hα, f, hf, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (span_range_rootVector a)
  intro β
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  change relativeWeylAction a (QuotientGroup.mk n) (rootVector a β) =
    Module.reflection hf (rootVector a β)
  apply Subtype.ext
  rw [Module.reflection_apply]
  have hβ : relativeWeylAction a (QuotientGroup.mk n) (rootVector a β) =
      rootVector a ⟨weylAction a n β.val, weylAction_mapsTo_relativeRoots a n β.property⟩ :=
    relativeWeylAction_mk_toRat a n β.property
  rw [hβ]
  change toRat (relativeWeylCharacterAction a (QuotientGroup.mk n) β.val) =
    toRat β.val - corootFunctional a ν (rootVector a β) • toRat α
  rw [ha, corootFunctional_rootVector, map_sub, map_zsmul, Int.cast_smul_eq_zsmul]

private theorem exists_coordinateReflection
    (α : characterLattice D.split) (hαB : α ∈ relativeRoots D.borelSplitInclusion)
    (hα : α ∈ relativeRoots D.splitInclusion) :
    ∃ i, IsRelativeReflection D.splitInclusion α
      (D.relativeWeylEquiv.symm (R.reflection i))⁻¹ := by
  have hpair (i : Fin R.count) :
      latticePairing D.split (D.positiveRoots i) (D.lattice.symm (R.coroot i)) = 2 := by
    rw [← D.pairing, D.lattice.apply_symm_apply, R.coroot_pairing]
  rcases (D.positiveRoots_complete α).mp hαB with ⟨i, rfl⟩ | ⟨i, _, _, he⟩
  · exact ⟨i, isRelativeReflection_of_integral_formula D _ hα _ (hpair i) _
      (coordinateReflection_formula D i)⟩
  · let c := D.lattice.symm (R.coroot i)
    have hc : latticePairing D.split α (2 • c) = 2 := by
      have h := hpair i
      change latticePairing D.split (D.positiveRoots i) c = 2 at h
      rw [← he, two_nsmul, map_add, LinearMap.add_apply] at h
      rw [two_nsmul, map_add, h]
    refine ⟨i, isRelativeReflection_of_integral_formula D α hα (2 • c) hc _ ?_⟩
    intro χ
    rw [coordinateReflection_formula D i]
    change χ - latticePairing D.split χ c • D.positiveRoots i =
      χ - latticePairing D.split χ (2 • c) • α
    simp only [← he, two_nsmul, map_add, add_zsmul, smul_add]

private theorem coordinateReflections_generate (hroot : HasRelativeRootSystem D.splitInclusion)
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hB : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) : Subgroup.closure (Set.range R.reflection) = ⊤ := by
  let H := Subgroup.closure (Set.range R.reflection)
  let e := D.relativeWeylEquiv
  have hC := relativeWeylCoxeter k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  have hle : Subgroup.closure (simpleRelativeReflections D.splitInclusion ν) ≤
      H.comap e.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro w ⟨α, hα, hw⟩
    obtain ⟨i, hi⟩ := exists_coordinateReflection D α
      ((D.mem_borelSplitRoots_iff ν hν hB α).mpr hα.1) hα.1.1
    have he := hroot.eq_of_isRelativeReflection hw hi
    change e w ∈ H
    rw [he, e.map_inv, e.apply_symm_apply]
    exact H.inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)
  rw [hC.closure_simpleRelativeReflections_eq_top] at hle
  apply top_unique
  intro w _
  have hw : e (e.symm w) ∈ H := hle (show e.symm w ∈ ⊤ from trivial)
  rwa [e.apply_symm_apply] at hw

private def hasRelativeHalf (α : characterLattice D.split) : Prop :=
  ∃ β ∈ relativeRoots D.splitInclusion, 2 • β = α

private theorem hasRelativeHalf_equiv
    (e : characterLattice D.split ≃ₗ[ℤ] characterLattice D.split)
    (he : ∀ β, e β ∈ relativeRoots D.splitInclusion ↔ β ∈ relativeRoots D.splitInclusion)
    (α : characterLattice D.split) :
    hasRelativeHalf D (e α) ↔ hasRelativeHalf D α := by
  have hdouble (β : characterLattice D.split) : e (2 • β) = 2 • e β :=
    map_nsmul e.toAddEquiv.toAddMonoidHom 2 β
  constructor
  · rintro ⟨β, hβ, hh⟩
    obtain ⟨c, rfl⟩ := e.surjective β
    exact ⟨c, (he c).mp hβ, e.injective ((hdouble c).trans hh)⟩
  · rintro ⟨β, hβ, hh⟩
    exact ⟨e β, (he β).mpr hβ, by rw [← hdouble, hh]⟩

private theorem hasRelativeHalf_iff
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hB : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (i : Fin R.count) (hi : 0 < latticePairing D.split (D.positiveRoots i) ν) :
    hasRelativeHalf D (D.positiveRoots i) ↔ ∃ f, R.kind i = .multipliable f := by
  constructor
  · rintro ⟨β, hβ, hh⟩
    rw [← hh, two_nsmul, map_add, LinearMap.add_apply] at hi
    have hβB := (D.mem_borelSplitRoots_iff ν hν hB β).mpr ⟨hβ, by omega⟩
    rcases (D.positiveRoots_complete β).mp hβB with ⟨j, rfl⟩ | ⟨j, f, hj, hj'⟩
    · have hdouble : 2 • D.positiveRoots j ∈ relativeRoots D.borelSplitInclusion := by
        rw [hh]
        exact (D.positiveRoots_complete _).mpr (Or.inl ⟨i, rfl⟩)
      exact (D.nonmultipliable j hdouble).elim
    · have hji := D.positiveRoots_injective (hj'.symm.trans hh)
      exact ⟨f, hji ▸ hj⟩
  · rintro ⟨f, hf⟩
    obtain ⟨β, hh⟩ := D.halfRoot_exists i f hf
    have hβB := (D.positiveRoots_complete β).mpr (Or.inr ⟨i, f, hf, hh⟩)
    exact ⟨β, ((D.mem_borelSplitRoots_iff ν hν hB β).mp hβB).1, hh⟩

private theorem coordinateKinds_eq (hroot : HasRelativeRootSystem D.splitInclusion)
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hB : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (w : B.W) (i j : Fin R.count)
    (hw : (∀ τ, R.root i ((R.action w (Multiplicative.ofAdd τ)).toAdd) = R.root j τ) ∨
      ∀ τ, R.root i ((R.action w (Multiplicative.ofAdd τ)).toAdd) = -R.root j τ) :
    R.kind i = R.kind j := by
  let v := (D.relativeWeylEquiv.symm w)⁻¹
  let e := relativeWeylCharacterAction D.splitInclusion v
  have hform (τ : T.Lattice) :
      D.characterCoordinates (e (D.positiveRoots i)) τ =
        R.root i ((R.action w (Multiplicative.ofAdd τ)).toAdd) := by
    simp only [e, v, D.characterCoordinates_weyl_apply, D.relativeWeylEquiv.apply_symm_apply,
      D.characterCoordinates_positiveRoots]
  have hsign : e (D.positiveRoots i) = D.positiveRoots j ∨
      e (D.positiveRoots i) = -D.positiveRoots j := by
    rcases hw with h | h
    · left
      apply D.characterCoordinates.injective
      apply AddMonoidHom.ext
      intro τ
      rw [hform, D.characterCoordinates_positiveRoots, h]
    · right
      apply D.characterCoordinates.injective
      apply AddMonoidHom.ext
      intro τ
      have hneg : D.characterCoordinates (-D.positiveRoots j) =
          -D.characterCoordinates (D.positiveRoots j) :=
        map_neg D.characterCoordinates.toAddMonoidHom _
      rw [hform, hneg, D.characterCoordinates_positiveRoots, AddMonoidHom.neg_apply, h]
  have he (q : relativeWeylGroup D.splitInclusion) (α : characterLattice D.split) :
      (relativeWeylCharacterAction D.splitInclusion q α ∈ relativeRoots D.splitInclusion ↔
      α ∈ relativeRoots D.splitInclusion) ∧
      Module.finrank k (weightSpace D.splitInclusion
        (relativeWeylCharacterAction D.splitInclusion q α)) =
        Module.finrank k (weightSpace D.splitInclusion α) := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨weylAction_mem_roots_iff n α,
      MaximalSplitSubgroup.finrank_weightSpace_of_isNormalizingPoint
        (isNormalizingPoint_normalizingAut D.splitInclusion n) α⟩
  have hhalf_neg (α : characterLattice D.split) :
      hasRelativeHalf D (-α) ↔ hasRelativeHalf D α := by
    have hneg := relativeRootNegation k M.group M.reductive D.split D.splitInclusion
      D.isMaximalSplitTorus_splitInclusion
    refine hasRelativeHalf_equiv D (LinearEquiv.neg ℤ) (fun β => ?_) α
    change -β ∈ relativeRoots D.splitInclusion ↔ β ∈ relativeRoots D.splitInclusion
    exact ⟨fun h => by simpa only [neg_neg] using hneg (-β) h, hneg β⟩
  have hinv :
      (hasRelativeHalf D (D.positiveRoots i) ↔ hasRelativeHalf D (D.positiveRoots j)) ∧
      Module.finrank k (weightSpace D.splitInclusion (D.positiveRoots i)) =
        Module.finrank k (weightSpace D.splitInclusion (D.positiveRoots j)) := by
    have hh := hasRelativeHalf_equiv D e (fun α => (he v α).1) (D.positiveRoots i)
    have hd := (he v (D.positiveRoots i)).2
    rcases hsign with hp | hn
    · rw [hp] at hh hd
      exact ⟨hh.symm, hd.symm⟩
    · rw [hn] at hh hd
      exact ⟨hh.symm.trans (hhalf_neg _),
        hd.symm.trans (hroot.finrank_weightSpace_neg D.isSplitTorus_split _)⟩
  have hpos (l : Fin R.count) : 0 < latticePairing D.split (D.positiveRoots l) ν :=
    ((D.mem_borelSplitRoots_iff ν hν hB _).mp
      ((D.positiveRoots_complete _).mpr (Or.inl ⟨l, rfl⟩))).2
  have hdegree (l : Fin R.count) :
      Module.finrank k (weightSpace D.splitInclusion (D.positiveRoots l)) =
        (R.kind l).residueDegree :=
    (D.finrank_weightSpace_borel ν hB _ (hpos l).le).symm.trans (D.rootMultiplicity l)
  have hm := (hasRelativeHalf_iff D ν hν hB i (hpos i)).symm.trans
    (hinv.1.trans (hasRelativeHalf_iff D ν hν hB j (hpos j)))
  have hd := (hdegree i).symm.trans (hinv.2.trans (hdegree j))
  cases hi : R.kind i <;> cases hj : R.kind j <;> simp [hi, hj, RankOneKind.residueDegree] at hm hd ⊢
  all_goals exact hd

/-- The coordinate Weyl action is faithful, is generated by the root reflections, and preserves
the rank-one kind of a root taken to another up to sign. -/
theorem unramifiedRelativeWeylReflections (R : RootData T) (M : RationalBorelModel k B)
    (D : RationalRootModel M R) : UnramifiedRelativeWeylReflections R M D := by
  have hroot := relativeRootSystem k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  exact ⟨coordinateAction_injective D, coordinateReflections_generate D hroot ν hν hB,
    coordinateKinds_eq D hroot ν hν hB⟩

end Langlands.BaseChange.Unitary.PrincipalSeries
