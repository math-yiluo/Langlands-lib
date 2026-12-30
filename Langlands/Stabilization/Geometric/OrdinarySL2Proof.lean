import Langlands.Stabilization.Geometric.OrdinarySL2
import Langlands.Stabilization.Geometric.OrdinaryLeviExpansionProof
import Langlands.Stabilization.Geometric.TorusLeviTrace
import Langlands.Stabilization.Geometric.SL2LeviExpansionProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount
import Langlands.GroupScheme.Absolute.LowDimensionSolvableProof
import Langlands.GroupScheme.Reductive.SemisimpleRadicalCharacterizationProof
import Langlands.GroupScheme.Rational.SubgroupProductGeometry
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus
import Langlands.GroupScheme.Derived.BaseChangeElementary
import Langlands.GroupScheme.Derived.SemisimplePerfectReduction

/-! # Rank-one reduction of the proper Levi expansions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric

namespace SL2Diagonal

variable {F : Type} [Field F] [NumberField F]

private theorem isTorus_of_lt_three (C : Component F) (h : C.derivedDimension < 3) :
    IsTorus C.G := by
  have hs := C.cover.isSemisimple
  have := hs.isConnectedReductive.smooth
  have := hs.isConnectedReductive.isAffineHom
  have := hs.isConnectedReductive.connectedSpace
  let G := (GroupScheme.baseChange (toAlgebraicClosure F)).obj C.der
  have hg : IsSemisimple G := hs.baseChange_toAlgebraicClosure
  have := hg.isConnectedReductive.smooth
  have := hg.isConnectedReductive.isAffineHom
  have := hg.isConnectedReductive.connectedSpace
  have hd : Lie.dimension G = C.derivedDimension :=
    SubgroupProductOrbit.lie_dimension_baseChange C.der (toAlgebraicClosure F)
  have hsol := lowDimensionSolvable (AlgebraicClosure F) G (by rw [hd]; omega)
  have hn : (SubgroupFunctor.range (𝟙 G)).IsNormal := by
    intro T g x _ _
    exact SubgroupFunctor.mem_range.mpr ⟨g * x * g⁻¹, Category.comp_id _⟩
  have hbot := hg.hasTrivialSolvableRadical G (𝟙 G) (derivedSubgroup_total_admissible G).1
    hg.isConnectedReductive.smooth hg.isConnectedReductive.connectedSpace hsol hn
  have hc : (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map
      C.d)).ContainsCommutators := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact C.derived.containsCommutators.baseChange _
  apply C.reductive.isTorus_of_isSolvableGroupScheme
  unfold IsSolvableGroupScheme
  apply Group.isSolvable_of_comm
  intro x y
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (hc _ x y)
  have hz' : z ∈ (SubgroupFunctor.range (𝟙 G)).carrier _ := ⟨z, Category.comp_id z⟩
  rw [hbot] at hz'
  have h1 : z = 1 := hz'
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, ← hz, h1, MonObj.one_comp]

private theorem sl2_bound (C : Component F)
    (e : C.G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)) :
    C.derivedDimension ≤ 3 := by
  have := C.reductive.isAffineHom
  have := C.reductive.smooth
  have := C.derived.1.isAffineHom
  have : IsClosedImmersion C.d.hom.hom.left := C.derived.1
  have : Mono C.d.hom.hom := Over.mono_of_mono_left _
  have hl : Lie.dimension C.der ≤ Lie.dimension C.G :=
    LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective C.d F)
  exact hl.trans_eq ((Lie.dimension_eq_of_iso e).trans (SpecialLinear.lieDimension_fin_two F))

variable [DecidableEq (Place F)] {A : OrdinaryFamily F} {U : A.Solution}
    {D : U.Levels} {i : ↥A.settings} {X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i)}
    {B : U.AuxiliaryTraces i} {I : i.val.T.space →ₗ[ℂ] ℂ} {T : GeometricTrace (U.problem i)}

private theorem zero_difference (h : D.TraceInputs i X B I) (ht : D.TraceExpansions i X B I T)
    (he : ∀ e, IsEmpty (D.L ((A.system U.a).next i e)).Index) (f : i.val.T.space) :
    T.difference f = 0 := by
  obtain ⟨R⟩ := (h.2.2 f).2.2
  rw [((ht.1.2 f R.g R.matched).2 ⟨D⟩ h.2.1)]
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  have hz : (R.Y e).stableSum (R.g e) = 0 := by
    have := he e
    unfold GeometricLeviExpansion.stableSum
    exact finsum_of_isEmpty _
  rw [R.expansion e, hz, mul_zero]

end SL2Diagonal

open SL2Diagonal

theorem ordinarySL2 : OrdinarySL2Statement := by
  intro F _ _ _ A H U D i X P B I hs h
  let k := ((D.L i).levi P.j).embedding.index P.component
  have hq : i.val.G.toMultipleGroup.IsQuasiSplit :=
    ⟨k, IsQuasiSplit.of_iso P.ambient Elliptic.SL2.isQuasiSplit_group⟩
  have hd : (i.val.G.component k).derivedDimension ≤ 3 := sl2_bound _ P.ambient
  have he : ∀ e, IsEmpty (D.L ((A.system U.a).next i e)).Index := by
    intro e
    let E := (A.transfers i).aux e
    let l := Classical.choice E.H.nonempty
    have hl := (E.smaller l k).resolve_right fun hr => hr.2.2 hq
    have ht := isTorus_of_lt_three (E.H.component l) (hl.trans_le hd)
    exact OrbitalLevis.isEmpty_of_torus (A := U.problem ((A.system U.a).next i e))
      l ht (D.L ((A.system U.a).next i e))
  have hn := CoefficientCase.noProper_of_torus (A := ((D.L i).levi P.j).M) P.component
    (isTorus_of_lt_three _ ((((D.L i).levi P.j).proper P.component k).trans_le hd))
  let E := P.withFacts hq hn
  obtain ⟨T, ⟨ht, hx⟩, hu⟩ := ordinaryLeviExpansion H D i X B I hs h
  have htor := fun f => sl2LeviExpansion E T f (hx.2.1 f).1
  refine ⟨he, hq, hn, (htor 0).1, (htor 0).2.1, T, ⟨ht, hx, ?_⟩,
    fun T' ht' => hu T' ⟨ht'.1, ht'.2.1⟩⟩
  intro f
  obtain ⟨_, _, horb, hend, hres, hp, _⟩ := htor f
  have hz := zero_difference h hx he f
  have heq : T.endoscopicDifference f = T.residualDifference hq f := by
    apply sub_eq_zero.mp
    have hq' : (U.problem i).G.toMultipleGroup.IsQuasiSplit := hq
    simpa only [GeometricTrace.difference, dite_eq_left hq'] using hz
  have hstable : E.transferred f = E.stable f := by
    rw [hend, hres, horb] at heq
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) heq
  exact ⟨hz, horb, hstable, heq.trans hres, hres, hp⟩

end Langlands.Stabilization.Geometric
