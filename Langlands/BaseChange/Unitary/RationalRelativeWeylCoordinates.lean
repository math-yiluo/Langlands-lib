import Langlands.BaseChange.Unitary.RationalBorelWeylWeights
import Langlands.GroupScheme.Rational.DerivedCoverNormalizerLift
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Rational.WeylPositiveCocharacter
import Langlands.LocalField.ValuativeInfinite

/-! # The Weyl action on the integral coordinates of a geometric Borel -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Group.RelativeWeyl
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

private theorem normalizer_centralizer_map :
    (normalizerPoints D.splitInclusion).map M.points.toMonoidHom = normalizer B.borel.M ∧
      (centralizerPoints D.splitInclusion).map M.points.toMonoidHom = centralizer B.borel.M := by
  have : Infinite k := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField k
  let a := D.splitInclusion
  let j := M.torusToBorel ≫ M.borelMap
  let P := (rationalPoints.map j).range
  let S := (SubgroupFunctor.range a).carrier (Over.mk (𝟙 _))
  have hSP : S ≤ P := by
    rintro _ ⟨x, rfl⟩
    exact ⟨rationalPoints.map D.splitToTorus x, by
      change (x ≫ D.splitToTorus.hom.hom) ≫ j.hom.hom = x ≫ a.hom.hom
      simp only [a, j, Grp.comp_hom_hom, Category.assoc]⟩
  have hP : centralizerPoints a = P := by
    rw [← torusCentralizer_carrier_base, ← D.torusCentralizer_splitInclusion.2]
    rfl
  have hN : normalizerPoints a = normalizer P := by
    apply le_antisymm
    · rw [← hP]
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer
        (centralizerPoints_le_normalizerPoints a)).mp inferInstance
    · intro n hn
      let c := a ≫ (M.group.innerIso n).hom
      have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
      have : IsClosedImmersion j.hom.hom.left := M.isBorelPair.2.2.1
      obtain ⟨l, hl⟩ := D.isSplitTorus_split.exists_factor_of_kpoints j.hom.hom c.hom.hom
        (fun x => by
          have hx : x ≫ a.hom.hom ∈ P :=
            hSP (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
          obtain ⟨y, hy⟩ := (Subgroup.mem_normalizer_iff.mp hn _).mp hx
          refine ⟨y, ?_⟩
          change rationalPoints.map j y = x ≫ c.hom.hom
          rw [hy]
          change n * (x ≫ a.hom.hom) * n⁻¹ =
            x ≫ (a ≫ (M.group.innerIso n).hom).hom.hom
          simpa only [Grp.comp_hom_hom, Category.assoc, constantPoint_self] using
            (M.group.comp_innerIso_hom n _ (x ≫ a.hom.hom)).symm)
      apply D.isMaximalSplitTorus_splitInclusion.mem_normalizerPoints_of_commute_conjugate n
      intro U x y
      change Commute (x ≫ c.hom.hom) (y ≫ a.hom.hom)
      rw [← hl]
      change Commute (x ≫ l ≫ j.hom.hom) (y ≫ D.splitToTorus.hom.hom ≫ j.hom.hom)
      simp only [← Category.assoc]
      change ((x ≫ l) ≫ j.hom.hom) * ((y ≫ D.splitToTorus.hom.hom) ≫ j.hom.hom) =
        ((y ≫ D.splitToTorus.hom.hom) ≫ j.hom.hom) * ((x ≫ l) ≫ j.hom.hom)
      rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm (x ≫ l) (y ≫ D.splitToTorus.hom.hom)]
  have hZ : centralizerPoints a = Subgroup.centralizer (S : Set (rationalPoints M.group)) :=
    (normalizerPointsInfiniteField k M.group M.reductive D.split a
      D.isMaximalSplitTorus_splitInclusion.1).2
  have hTP : centralizer P = P := by
    apply le_antisymm
    · exact (Subgroup.centralizer_le hSP).trans_eq (hZ.symm.trans hP)
    · rintro _ ⟨x, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨y, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm y x]
  refine ⟨?_, ?_⟩
  · rw [hN, Subgroup.map_equiv_normalizer_eq P M.points]
    exact congrArg normalizer M.torus_eq
  · rw [hP, ← M.torus_eq]
    change P.map M.points.toMonoidHom = centralizer (P.map M.points.toMonoidHom)
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hc : x ∈ centralizer P := hTP.symm ▸ hx
      change M.points y * M.points x = M.points x * M.points y
      rw [← M.points.map_mul, ← M.points.map_mul, Subgroup.mem_centralizer_iff.mp hc y hy]
    · intro x hx
      refine ⟨M.points.symm x, ?_, M.points.apply_symm_apply x⟩
      rw [← hTP]
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he := Subgroup.mem_centralizer_iff.mp hx (M.points y) ⟨y, hy, rfl⟩
      apply M.points.injective
      simpa only [M.points.map_mul, M.points.apply_symm_apply] using he

private def normalizerEquiv : normalizerPoints D.splitInclusion ≃* normalizer B.borel.M :=
  (M.points.subgroupMap _).trans (MulEquiv.subgroupCongr D.normalizer_centralizer_map.1)

/-- The two Weyl quotients are identified by the given isomorphism on rational points. -/
def relativeWeylEquiv : relativeWeylGroup D.splitInclusion ≃* B.W :=
  QuotientGroup.congr _ _ D.normalizerEquiv (by
    ext n
    change n ∈ ((centralizerPoints D.splitInclusion).subgroupOf
      (normalizerPoints D.splitInclusion)).map D.normalizerEquiv.toMonoidHom ↔
      n ∈ denominator B.borel.M
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf]
    change (D.normalizerEquiv.symm n : rationalPoints M.group) ∈
      centralizerPoints D.splitInclusion ↔ (n : G) ∈ centralizer B.borel.M
    rw [← D.normalizer_centralizer_map.2, Subgroup.mem_map_equiv]
    have he : M.points (D.normalizerEquiv.symm n : rationalPoints M.group) = (n : G) :=
      congrArg Subtype.val (D.normalizerEquiv.apply_symm_apply n)
    have h := M.points.injective (he.trans (M.points.apply_symm_apply (n : G)).symm)
    rw [h])

private theorem relativeWeylEquiv_mk (n : normalizerPoints D.splitInclusion) :
    D.relativeWeylEquiv (QuotientGroup.mk n) = QuotientGroup.mk (D.normalizerEquiv n) :=
  rfl

/-- The coordinate action is the integral cocharacter action transported by the lattice
equivalence. -/
theorem lattice_action (w : relativeWeylGroup D.splitInclusion)
    (ν : cocharacterLattice D.split) :
    (R.action (D.relativeWeylEquiv w) (Multiplicative.ofAdd (D.lattice ν))).toAdd =
      D.lattice (relativeWeylCocharacterAction D.splitInclusion w ν) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  let a := D.splitInclusion
  let ν' := cocharacterAut (normalizingAut a n) ν
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm D.uniformizer
  let t := M.torusPoints (rationalPoints.map (ν.toMul ≫ D.splitToTorus) x)
  let t' := M.torusPoints (rationalPoints.map (ν'.toMul ≫ D.splitToTorus) x)
  have hn := isNormalizingPoint_normalizingAut a n
  have hc : ν'.toMul ≫ a = (ν.toMul ≫ a) ≫ (M.group.innerIso n.val).hom := by
    change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom (normalizingAut a n).hom) ≫ a =
      (CommGroupScheme.groupHom ν ≫ a) ≫ (M.group.innerIso n.val).hom
    rw [Category.assoc, ← hn, ← Category.assoc]
  have ht : torusAction B.borel.M (D.relativeWeylEquiv (QuotientGroup.mk n)) t = t' := by
    apply Subtype.ext
    rw [D.relativeWeylEquiv_mk, torusAction_mk_apply]
    change M.points n.val * M.points (rationalPoints.map (ν.toMul ≫ a) x) *
      (M.points n.val)⁻¹ = M.points (rationalPoints.map (ν'.toMul ≫ a) x)
    rw [hc]
    have hp : rationalPoints.map ((ν.toMul ≫ a) ≫ (M.group.innerIso n.val).hom) x =
        n.val * rationalPoints.map (ν.toMul ≫ a) x * n.val⁻¹ := by
      simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc, constantPoint_self]
        using M.group.comp_innerIso_hom n.val _ (x ≫ (ν.toMul ≫ a).hom.hom)
    rw [hp, M.points.map_mul, M.points.map_mul, M.points.map_inv]
  have hv := R.valuation_equivariant (D.relativeWeylEquiv (QuotientGroup.mk n)) t
  rw [ht, D.valuation_uniformizer ν', D.valuation_uniformizer ν] at hv
  exact congrArg Multiplicative.toAdd hv.symm

/-- On integral functionals, precomposition by the coordinate action is the inverse
of the geometric character action. -/
theorem characterCoordinates_weyl_apply (w : relativeWeylGroup D.splitInclusion)
    (α : characterLattice D.split) (τ : T.Lattice) :
    D.characterCoordinates (relativeWeylCharacterAction D.splitInclusion w⁻¹ α) τ =
      D.characterCoordinates α
        ((R.action (D.relativeWeylEquiv w) (Multiplicative.ofAdd τ)).toAdd) := by
  obtain ⟨ν, rfl⟩ := D.lattice.surjective τ
  rw [D.lattice_action, D.characterCoordinates_apply, D.characterCoordinates_apply,
    D.lattice.symm_apply_apply, D.lattice.symm_apply_apply, latticePairing_relativeWeyl_right]

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
