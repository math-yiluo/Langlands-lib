import Langlands.BaseChange.Unitary.SimpleRootBallWeight
import Langlands.GroupScheme.Dynamic.CommonCentralizerDeterminantBalance
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Rational.RootSubgroupRepresentability
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.Representation.Aubert.General.UnipotentIntersectionHaarDeterminant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # The Haar factor for conjugation by a simple root step -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] subgroupMeasurableSpace

/-- Transport conjugation on a closed subgroup along an identification of the ambient groups. -/
theorem exists_conjugation_transport {H G : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (e : H ≃* G) (he : IsHomeomorph e)
    (U : Subgroup H) (hU : IsClosed (U : Set H)) (V : Subgroup G) (hV : IsClosed (V : Set G))
    (h : U.map e.toMonoidHom = V) (g : Subgroup.normalizer (U : Set H)) :
    ∃ C : V ≃ₜ* V, (∀ x : V, (C x : G) = e g * x * (e g)⁻¹) ∧
      (letI := locallyCompactSpace_of_isClosed hV
       mulEquivHaarChar C = (HaarModulus.closedNormalizerCharacter U hU g : ℝ≥0)) := by
  have hmem (x : G) : x ∈ V ↔ e.symm x ∈ U := by rw [← h, Subgroup.mem_map_equiv]
  let f : V ≃ₜ* U :=
    { toFun := fun x => ⟨e.symm x, (hmem _).mp x.property⟩
      invFun := fun y => ⟨e y, (hmem _).mpr (by rw [e.symm_apply_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul e.symm (x : G) (y : G))
      continuous_toFun := ((e.toEquiv.isHomeomorph_iff.mp he).2.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.continuous.comp continuous_subtype_val).subtype_mk _ }
  let C := (f.trans (HaarModulus.normalizerConj U g)).trans f.symm
  have ht (x : V) : (f (C x) : H) = g * (f x : H) * (g : H)⁻¹ := by
    change (f (f.symm _) : H) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have := locallyCompactSpace_of_isClosed hV
  refine ⟨C, fun x => ?_, CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
    U hU g f C ht⟩
  have hx : e.symm (C x) = g * e.symm x * (g : H)⁻¹ := ht x
  simpa only [e.apply_symm_apply, map_mul, map_inv] using congrArg e hx

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

/-- Convert the scaling of the determinant line to residue parameters. -/
theorem inverse_distribHaarChar (i : Fin R.count) :
    (distribHaarChar k (D.uniformizer ^ ((R.kind i).weightedMultiplicity * 2)))⁻¹ =
      ((R.kind i).qRoot T.q : ℝ≥0) ^ 2 * (R.kind i).qHalf T.q := by
  have hπ : distribHaarChar k D.uniformizer = (T.q : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue,
      LocalField.residueNormalizedAbsoluteValue_of_ne_zero k D.uniformizer.ne_zero]
    have h : FML.normalizedMultiplicativeValuation k (D.uniformizer : k) =
        WithZero.exp (-1) := D.ord_uniformizer
    rw [h, WithZero.log_exp, zpow_neg_one, NNReal.coe_inv, NNReal.coe_natCast, D.q_eq]
    rfl
  rw [map_pow, hπ, inv_pow, inv_inv]
  cases R.kind i <;> simp only [RankOneKind.qRoot, RankOneKind.residueDegree,
    RankOneKind.qHalf, RankOneKind.weightedMultiplicity, Nat.cast_pow, Nat.cast_one, mul_one,
    ← pow_mul, ← pow_add]
  congr 1
  ring

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono
private local instance : Smooth M.group.X.hom := M.reductive.smooth

variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  {i : Fin R.count} (n : B.WeylRepresentative) (hn : n.classOf = R.reflection i)
  (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (h2 : R.root i (D.lattice ν) = 2)

local notation "V" => B.intertwiningRadical n

include hn hν hP h2 in
/-- Conjugation by the step is a continuous automorphism on the intertwining radical
whose inverse scales Haar measure by the two-step volume ratio. -/
theorem exists_haar_step (hi : i ∈ R.simple) :
    ∃ C : V ≃ₜ* V, (∀ x : V, (C x : G) = (torusAt D ν : G) * x * (torusAt D ν : G)⁻¹) ∧
      (letI := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
       mulEquivHaarChar C.symm = ((R.kind i).qRoot T.q : ℝ≥0) ^ 2 * (R.kind i).qHalf T.q) := by
  obtain ⟨b, hb⟩ := exists_base D i
  let w : relativeWeylGroup D.splitInclusion := QuotientGroup.mk (lift D n)
  have hw : D.relativeWeylEquiv w = R.reflection i := class_lift D n hn
  let ξ := relativeWeylCocharacterAction D.splitInclusion w (-ν)
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  let ψ := CommGroupScheme.groupHom ξ ≫ D.splitInclusion
  have hχ : SubgroupFunctor.range D.splitInclusion ≤ Dynamic.centralizer χ :=
    range_le_centralizer_groupHom_comp _ _
  have hψ : SubgroupFunctor.range D.splitInclusion ≤ Dynamic.centralizer ψ :=
    range_le_centralizer_groupHom_comp _ _
  have hχψ : SubgroupFunctor.range χ ≤ Dynamic.centralizer ψ := by
    intro W x hx
    apply hψ W
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨t ≫ (CommGroupScheme.groupHom ν).hom.hom, ?_⟩
    exact Category.assoc t (CommGroupScheme.groupHom ν).hom.hom D.splitInclusion.hom.hom
  have hint : Dynamic.unipotent χ ⊓ Dynamic.unipotent ψ = subgroup D.splitInclusion b :=
    common_unipotent D hb ν hν hP w hw hi
  have hb0 := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)).1.1
  obtain ⟨U, j, hj, hjc⟩ := subgroup_isClosedRepresentable D.isSplitTorus_split D.splitInclusion b hb0
  rw [← hint] at hj
  have : IsAffineHom U.X.hom := hjc.isAffineHom
  have : LocallyOfFiniteType U.X.hom := hjc.locallyOfFiniteType
  have : IsAffineHom D.split.X.hom := D.isSplitTorus_split.isAffineHom
  have : IsAffine D.split.X.left := isAffine_of_isAffineHom D.split.X.hom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  have : T2Space k := BruhatTits.localField_t2Space k
  have : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  have : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  have : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  have : NonarchimedeanGroup (rationalPoints M.group) := affineRationalPoint_nonarchimedeanGroup M.group
  let W := (Dynamic.unipotent χ ⊓ Dynamic.unipotent ψ).carrier (Over.mk (𝟙 _))
  have hW : IsClosed (W : Set (rationalPoints M.group)) := isClosed_rationalPoint_subgroup k _ j hj hjc
  have hmap : W.map M.points.toMonoidHom = V := by
    unfold W
    rw [hint]
    exact rootPts_map D hb ν hν hP n hn hi
  let t := CocharacterUniformizer.cocharacterPoints k D.split ν D.uniformizer
  let g := Dynamic.centralizingUnipotentIntersectionNormalizerHom χ ψ D.splitInclusion hχ hψ t
  obtain ⟨C, hC, hc⟩ := exists_conjugation_transport M.points M.topology W hW V
    (B.isClosed_intertwiningRadical n) hmap g
  have ht : M.points (g : rationalPoints M.group) = (torusAt D ν : G) := by
    rw [torusAt_val]
    rfl
  rw [ht] at hC
  refine ⟨C, hC, ?_⟩
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
  let c := Lie.finiteCoordinates U
  have hdet := Dynamic.centralizingUnipotentIntersectionAction_characterRestrict_determinant
    D.isSplitTorus_split D.splitInclusion ν ξ D.splitInclusion (𝟙 _) (Category.id_comp _) hχ hψ hj c
  rw [characterRestrict_id, AddMonoidHom.id_apply] at hdet
  have hhaar := unipotentIntersectionHaarDeterminant M.group χ ψ hχψ D.splitInclusion hχ hψ hj c hW t
  rw [mulEquivHaarChar_symm, hc, ← inverse_distribHaarChar D i]
  have heval := (congrArg (fun a => rationalCharacterEval a t) hdet).trans
    (common_weight_eval D hb ν hν hP w hw hi h2)
  exact congrArg Inv.inv (hhaar.trans (congrArg (distribHaarChar k) heval))

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
