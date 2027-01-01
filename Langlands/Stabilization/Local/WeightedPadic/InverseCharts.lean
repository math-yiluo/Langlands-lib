import Langlands.Stabilization.Local.WeightedPadic.ContractingCharts
import Langlands.Stabilization.Local.WeightedPadic.DynamicChamber
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Langlands.GroupScheme.Dynamic.SignedParabolicComparison
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Realizing opposite contractions with the same twisting origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

namespace InverseCharts

private theorem normalize [CharZero F] (Q : SourceLevi M N)
    (P : SchemeParabolic M N (Q.L.levi ≫ Q.L.incl) Q.L.z)
    {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M.G} (hp : P.IsDynamic ν) :
    ∃ R : SourceLevi M N, SameLevi Q R ∧
      SubgroupFunctor.range (R.L.radical ≫ R.L.incl) = Dynamic.unipotent ν := by
  obtain ⟨T, i, hi⟩ := exists_maximalSplitTorus M.G
  obtain ⟨K, hK, _⟩ := semistandardCompact M.D.reductive i hi
  let J := P.toCoordinates K hK.maximal.1 hK.maximal.2.1
  have hu : J.levi ≫ J.incl = Q.L.levi ≫ Q.L.incl := P.inclusion
  have he : J.chart.i = Q.L.chart.i := by
    ext m
    rw [J.points, Q.L.points, hu]
  have hj : J.chart.j = Q.L.chart.j := funext fun m => by
    rw [J.origin, Q.L.origin, he]
    rfl
  obtain ⟨R, e, hf, hl, hj', _, _⟩ := (sourceChartNormalization Q).1 J hu hj K hK.maximal.1
    (hK.factor J)
  refine ⟨R, ⟨(hl.trans hu).symm, ?_⟩, ?_⟩
  · have h := congrFun (hj'.trans hj) 1
    simpa only [Q.L.origin, R.L.origin, map_one, one_mul] using h.symm
  · have h := SubgroupFunctor.range_comp_eq_of_range_eq _ _ J.incl
      ((R.L.unipotent.comp_iso e).1.range_eq J.unipotent.1)
    rw [Category.assoc, hf] at h
    exact h.trans hp.radical.2

private theorem neg_fixed {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ N.G} (c : cocharacterLattice A)
    (hf : (CommGroupScheme.groupHom c ≫ a) ≫ N.α.hom = CommGroupScheme.groupHom c ≫ a) :
    (CommGroupScheme.groupHom (-c) ≫ a) ≫ N.α.hom = CommGroupScheme.groupHom (-c) ≫ a := by
  have hc : Gm.powerHom _ (-1) ≫ c = -c := by
    simp only [Gm.powerHom_apply, neg_one_zsmul, Preadditive.neg_comp, Category.id_comp]
  rw [← hc]
  change ((CommGroupScheme.groupHom (Gm.powerHom _ (-1)) ≫ CommGroupScheme.groupHom c) ≫ a) ≫
    N.α.hom = (CommGroupScheme.groupHom (Gm.powerHom _ (-1)) ≫ CommGroupScheme.groupHom c) ≫ a
  rw [Category.assoc _ _ a, Category.assoc _ _ N.α.hom, hf]

end InverseCharts

set_option maxHeartbeats 1000000 in
/-- Negate the invariant central cocharacter defining the given parabolic. -/
theorem contractingCharts : ContractingCharts := by
  intro F _ _ _ _ _ M N _ _ Q _
  obtain ⟨ψ, hψ, hf, hp⟩ := Q.L.exists_invariantCocharacter
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F N.G N.D.reductive).1
  obtain ⟨f, he⟩ := ha.exists_factor isSplitTorus_gm hψ
  let c : cocharacterLattice A := Additive.ofMul f
  have he' : CommGroupScheme.groupHom c ≫ a = ψ := he
  let i := a ≫ Q.L.levi ≫ Q.L.incl
  have hv : CommGroupScheme.groupHom c ≫ i = ψ ≫ Q.L.levi ≫ Q.L.incl := by
    rw [show i = _ from rfl, ← Category.assoc, he']
  have hq : (Dynamic.centralizer (CommGroupScheme.groupHom (-c) ≫ i)).IsRepresentedBy
      (Q.L.levi ≫ Q.L.incl) := by
    rw [Dynamic.centralizer_groupHom_neg, hv]
    exact Q.L.leviRepresents ψ hp
  have hfix := InverseCharts.neg_fixed (N := N) (a := a) c (by rw [he']; exact hf)
  obtain ⟨P, hP⟩ := SchemeParabolic.exists_dynamic Q (i := i) (t := a) (ξ := -c) rfl
    (ha.isCentralSplitTorus.isCentral.comp _) hfix hq
  obtain ⟨R, hr, hR⟩ := InverseCharts.normalize Q P hP
  let x := SplitTorusValuation.uniformizerUnit F
  have hx : (Plancherel.fieldOrderUnits F x).toAdd = 1 := SplitTorusValuation.fieldOrderUnits_uniformizerUnit F
  let u := CocharacterUniformizer.cocharacterPoints F A c x
  let z : Subgroup.center (rationalPoints N.G) := ⟨rationalPoints.map a u,
    ha.isCentralSplitTorus.isCentral.map_mem_center u⟩
  refine ⟨R, z, hr, ⟨A, a, c, x, ha, ?_, hx, rfl⟩, ⟨A, a, -c, x, ha, ?_, hx, ?_⟩⟩
  · rw [← Category.assoc, he']
    exact Dynamic.range_comp_radical_eq_unipotent_of_reductive M.D.reductive _ Q.L.incl hp
      Q.L.radical Q.L.unipotent.1
  · rw [← hr.1]
    exact hR
  · have hu : CocharacterUniformizer.cocharacterPoints F A (-c) x = u⁻¹ :=
      map_inv (CocharacterUniformizer.latticeSection F A) (Multiplicative.ofAdd c)
    rw [hu, map_inv]
    rfl

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
