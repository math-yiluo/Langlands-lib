import Langlands.BaseChange.Unitary.IntegralWeylFactor
import Langlands.BaseChange.Unitary.RationalBorelModelIntegralPair
import Langlands.BaseChange.Unitary.RationalRelativeWeylCoordinates
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamber
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness

/-! # The integral level, Weyl representatives and the coroot chamber -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.Group.RelativeWeyl
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

namespace RationalBorelModel

open IntegralParabolicCovering

variable (M : RationalBorelModel k B)

/-- Density of local points promotes point normalization to scheme normalization. -/
private theorem normalizes_torus (g : rationalPoints M.group)
    (hg : M.points g ∈ normalizer B.borel.M) :
    g ∈ normalizerPoints (M.torusToBorel ≫ M.borelMap) := by
  let j := M.torusToBorel ≫ M.borelMap
  let P := (rationalPoints.map j).range
  have hP : g ∈ normalizer P := by
    rw [← M.torus_eq] at hg
    change M.points g ∈ Subgroup.normalizer ((P.map M.points.toMonoidHom) : Set G) at hg
    rw [← Subgroup.map_equiv_normalizer_eq P M.points] at hg
    simpa only [MulEquiv.symm_apply_apply] using Subgroup.mem_map_equiv.mp hg
  have hT := M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  have : Smooth M.torus.X.hom := hT.smooth
  have : IsAffineHom M.torus.X.hom := hT.isAffineHom
  have : ConnectedSpace M.torus.X.left := M.isBorelPair.2.1.connectedSpace
  have : IsClosedImmersion j.hom.hom.left := M.isBorelPair.2.2.1
  have hconj (n : rationalPoints M.group) (hn : n ∈ normalizer P) :
      SubgroupFunctor.range (j ≫ (M.group.innerIso n).hom) ≤ SubgroupFunctor.range j := by
    apply SubgroupFunctor.range_le_of_localField_points M.isBorelPair.2.2.1
    intro x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have h := (Subgroup.mem_normalizer_iff.mp hn (y ≫ j.hom.hom)).mp ⟨y, rfl⟩
    change y ≫ (j ≫ (M.group.innerIso n).hom).hom.hom ∈ (SubgroupFunctor.range j).carrier _
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    exact h
  apply torusNormalizer_le_normalizerPoints j
  intro V a x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  constructor
  · have h := hconj g hP V ⟨y, rfl⟩
    change y ≫ (j ≫ (M.group.innerIso g).hom).hom.hom ∈ (SubgroupFunctor.range j).carrier V at h
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom] at h
    simpa only [comp_eq_constantPoint a g] using h
  · have h := hconj g⁻¹ ((normalizer P).inv_mem hP) V ⟨y, rfl⟩
    change y ≫ (j ≫ (M.group.innerIso g⁻¹).hom).hom.hom ∈ (SubgroupFunctor.range j).carrier V at h
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom] at h
    simpa only [constantPoint_inv, inv_inv, comp_eq_constantPoint a g] using h

private theorem factor_normalizer (g : rationalPoints M.group)
    (hg : M.points g ∈ normalizer B.borel.M) :
    ∃ (a : rationalPoints M.torus.toGrp) (x : M.model.integralSections),
      rationalPoints.map (M.torusToBorel ≫ M.borelMap) a * M.model.integralPointMap x = g := by
  let s := Spec.algebraMap ↥𝒪[k] k
  let t := M.torusModelHom.hom
  let y := rationalPoints.map M.model.genericIso.inv g
  have hy : y ∈ normalizerPoints (T := (CommGroupScheme.baseChange s).obj M.integralTorus)
      ((GroupScheme.baseChange s).map t) := by
    apply (mem_normalizerPoints_transport_iff M.integralTorusGenericIso M.model.genericIso
      (j := M.torusToBorel ≫ M.borelMap) M.torusModelHom.generic_comm y).mp
    change g ≫ (M.model.genericIso.inv ≫ M.model.genericIso.hom).hom.hom ∈ _
    rw [Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    exact M.normalizes_torus g hg
  let := IsTopologicalAddGroup.rightUniformSpace k
  have := isUniformAddGroup_of_addCommGroup (G := k)
  obtain ⟨h, x, hx⟩ := exists_torus_integral_factor (T := M.integralTorus) k t M.model_reductive
    M.integralTorus_isTorus M.integralTorus_closed M.integralBorelPair.2 y hy
  refine ⟨rationalPoints.map M.torusModel.genericIso.hom
      ((baseChangeBasePointsEquiv s M.torusModel.group).symm h), x, ?_⟩
  rw [← genericPoint_map M.model M.torusModel M.torusModelHom h, integralPointMap_eq,
    ← map_mul, ← map_mul, hx]
  exact genericPoint_eq M.model g

include M in
/-- Every Weyl class for the point torus meets the specified integral level. -/
theorem surjective_weylRepresentative :
    Function.Surjective (BorelData.WeylRepresentative.classOf (B := B)) := by
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨a, x, hx⟩ := M.factor_normalizer (M.points.symm n.val) (by simp)
  let t := M.torusPoints a
  have ht : (t : G) ∈ centralizer B.borel.M := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    rw [← M.torus_eq] at hy
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hy
    let f := M.points.toMonoidHom.comp (rationalPoints.map (M.torusToBorel ≫ M.borelMap))
    change f b * f a = f a * f b
    rw [← map_mul, ← map_mul, mul_comm b a]
  let m : normalizer B.borel.M := ⟨t, Subgroup.le_normalizer t.property⟩
  refine ⟨⟨m⁻¹ * n, ?_⟩, ?_⟩
  · rw [← M.level_eq]
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    change M.points (M.model.integralPointMap x) = (t : G)⁻¹ * n.val
    rw [eq_inv_mul_iff_mul_eq]
    have he := congrArg M.points hx
    rw [map_mul, MulEquiv.apply_symm_apply] at he
    exact he
  · change QuotientGroup.mk (m⁻¹ * n) = (QuotientGroup.mk n : B.W)
    have he : (QuotientGroup.mk m : B.W) = 1 := (QuotientGroup.eq_one_iff m).mpr ht
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, inv_one, one_mul]

end RationalBorelModel

/-- On a compact group a countable torsion-free quotient with closed kernel is trivial. -/
private theorem trivial_of_closed_ker {H L : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [Group L] [Countable L] [IsMulTorsionFree L]
    (f : H →* L) (hc : IsClosed (f.ker : Set H)) (p : H) : f p = 1 := by
  have hclosed (l : L) : IsClosed {x | f x = l} := by
    by_cases h : ∃ a, f a = l
    · obtain ⟨a, rfl⟩ := h
      convert hc.preimage (show Continuous (fun x : H => x * a⁻¹) by fun_prop) using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    · simp only [not_exists] at h
      simp [h]
  obtain ⟨l, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩)
  have he : f a = l := show a ∈ {x | f x = l} from interior_subset ha
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro b
    have hb : ContinuousAt (fun x => a * (b⁻¹ * x)) b := by fun_prop
    have hmem : {x | f x = l} ∈ 𝓝 (a * (b⁻¹ * b)) := by
      simpa only [inv_mul_cancel, mul_one] using mem_interior_iff_mem_nhds.mp ha
    filter_upwards [hb.preimage_mem_nhds hmem] with x hx
    change f (a * (b⁻¹ * x)) = l at hx
    rwa [map_mul, map_mul, map_inv, he, mul_eq_left, inv_mul_eq_one, eq_comm] at hx
  have : Finite f.range := hl.range_finite.to_subtype
  obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite (f.rangeRestrict p)).exists_pow_eq_one
  apply (pow_eq_one_iff_left hn.ne').mp
  have h' := congrArg f.range.subtype h
  rw [map_pow, map_one] at h'
  exact h'

/-- Projecting the Borel level to the torus preserves integrality. -/
theorem TorusCoordinates.projection_mem_level [IsTopologicalGroup G] (T : TorusCoordinates B)
    (p : B.borel.P) (hp : (p : G) ∈ B.level.subgroup) :
    (B.borel.projection p : G) ∈ B.level.subgroup := by
  let K := BorelData.restrictLevel B.level B.borel.P B.borel.closed_P
  let f := (T.valuation.comp B.borel.projection).comp K.subgroup.subtype
  let S := (B.borel.U : Set G) * (Subtype.val '' (B.torusLevel.subgroup : Set B.borel.M))
  have hS : IsClosed S := B.borel.closed_U.mul_right_of_isCompact
    (B.torusLevel.isCompact.image continuous_subtype_val)
  have hker : (f.ker : Set K.subgroup) = (fun q : K.subgroup => (q.val : G)) ⁻¹' S := by
    ext q
    change T.valuation (B.borel.projection q.val) = 1 ↔ (q.val : G) ∈ S
    rw [← MonoidHom.mem_ker, T.ker_valuation]
    constructor
    · intro h
      exact ⟨_, (B.borel.decomposition q.val).1.property, _,
        ⟨B.borel.projection q.val, h, rfl⟩, B.borel.decomposition_val q.val⟩
    · rintro ⟨u, hu, _, ⟨m, hm, rfl⟩, e⟩
      have eq : q.val = B.borel.combine ⟨u, hu⟩ m := Subtype.ext e.symm
      rwa [eq, B.borel.projection_combine]
  have : CompactSpace K.subgroup := isCompact_iff_compactSpace.mp K.isCompact
  have hc : IsClosed (f.ker : Set K.subgroup) := by
    rw [hker]
    exact hS.preimage (continuous_subtype_val.comp continuous_subtype_val)
  change B.borel.projection p ∈ B.torusLevel.subgroup
  rw [← T.ker_valuation]
  have : Countable (Multiplicative (Fin T.rank → ℤ)) := inferInstanceAs (Countable (Fin T.rank → ℤ))
  exact trivial_of_closed_ker f hc ⟨p, hp⟩

namespace RootData

variable (R : RootData T)

private def actAdd (w : B.W) : T.Lattice →+ T.Lattice :=
  AddMonoidHom.mk' (fun x => (R.action w (Multiplicative.ofAdd x)).toAdd) fun a b => by
    exact congrArg Multiplicative.toAdd (map_mul (R.action w)
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))

private theorem actAdd_mul (w v : B.W) (x : T.Lattice) :
    R.actAdd (w * v) x = R.actAdd w (R.actAdd v x) := by
  change (R.action (w * v) (Multiplicative.ofAdd x)).toAdd = _
  rw [map_mul]
  rfl

variable [Fintype B.W]

/-- The sum of products of all Weyl translates of the root functionals. -/
private def pairingSum (x y : T.Lattice) : ℤ :=
  ∑ w : B.W, ∑ i, R.root i (R.actAdd w x) * R.root i (R.actAdd w y)

private theorem pairingSum_invariant (x y : T.Lattice) (v : B.W) :
    R.pairingSum (R.actAdd v x) (R.actAdd v y) = R.pairingSum x y := by
  unfold pairingSum
  simp only [← actAdd_mul]
  exact Equiv.sum_comp (Equiv.mulRight v) (fun w =>
    ∑ i, R.root i (R.actAdd w x) * R.root i (R.actAdd w y))

private theorem pairingSum_coroot_pos (i : Fin R.count) :
    0 < R.pairingSum (R.coroot i) (R.coroot i) := by
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ?_⟩
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have he : R.actAdd 1 (R.coroot i) = R.coroot i := by
    change (R.action 1 (Multiplicative.ofAdd (R.coroot i))).toAdd = _
    rw [map_one]
    rfl
  rw [he, R.coroot_pairing]
  norm_num

private theorem pairingSum_reflection (x : T.Lattice) (i : Fin R.count) :
    2 * R.pairingSum x (R.coroot i) =
      R.root i x * R.pairingSum (R.coroot i) (R.coroot i) := by
  have hs (y : T.Lattice) : R.actAdd (R.reflection i) y = y - R.root i y • R.coroot i :=
    R.reflection_action i y
  have hc : R.actAdd (R.reflection i) (R.coroot i) = -R.coroot i := by
    rw [hs, R.coroot_pairing]
    abel
  have h := R.pairingSum_invariant x (R.coroot i) (R.reflection i)
  rw [hc, hs] at h
  have he : R.pairingSum (x - R.root i x • R.coroot i) (-R.coroot i) =
      R.root i x * R.pairingSum (R.coroot i) (R.coroot i) - R.pairingSum x (R.coroot i) := by
    simp only [pairingSum, map_sub, map_zsmul, map_neg]
    simp only [zsmul_eq_mul, Int.cast_id, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at h
  linarith

/-- An integral vector strictly positive on all roots gives a real additive
functional strictly positive on all coroots. -/
theorem exists_positive_coroot_functional (x : T.Lattice) (hx : R.IsRegularPositive x) :
    ∃ ν : T.Lattice →+ ℝ, ∀ i, 0 < ν (R.coroot i) := by
  refine ⟨AddMonoidHom.mk' (fun y => (R.pairingSum x y : ℝ)) ?_, ?_⟩
  · intro a b
    simp only [pairingSum, map_add, mul_add, Finset.sum_add_distrib, Int.cast_add]
  · intro i
    change (0 : ℝ) < (R.pairingSum x (R.coroot i) : ℝ)
    have hp := mul_pos (hx i) (R.pairingSum_coroot_pos i)
    rw [← R.pairingSum_reflection] at hp
    exact_mod_cast (show 0 < R.pairingSum x (R.coroot i) by omega)

end RootData

/-- The integral Borel projection, integral Weyl representatives and a common
strictly positive direction for the coroots of a rational root model. -/
theorem unramifiedHyperspecialChamber (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    UnramifiedHyperspecialChamber R M D := by
  refine ⟨T.projection_mem_level, M.surjective_weylRepresentative, ?_⟩
  have : Finite (relativeWeylGroup D.splitInclusion) :=
    M.reductive.finite_relativeWeylGroup _ D.isMaximalSplitTorus_splitInclusion
  have : Finite B.W := Finite.of_surjective D.relativeWeylEquiv D.relativeWeylEquiv.surjective
  let := Fintype.ofFinite B.W
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  apply R.exists_positive_coroot_functional (D.lattice ν)
  intro i
  rw [D.pairing]
  exact ((D.mem_borelSplitRoots_iff ν hν hB _).mp (D.positiveRoots_mem i)).2

end Langlands.BaseChange.Unitary.PrincipalSeries
