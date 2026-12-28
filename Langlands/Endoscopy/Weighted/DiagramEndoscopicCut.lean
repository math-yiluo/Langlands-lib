import Langlands.Endoscopy.Weighted.DiagramSignedRows
import Langlands.Endoscopy.Weighted.CentralizerConjugation
import Langlands.Endoscopy.Weighted.PrimeToFixedReduction
import Langlands.Ngo.Endoscopy.CentralizerProof

/-! # Ordinary centralization of endoscopic root and coroot pairs -/
noncomputable section
open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard GaloisPointComparison

variable {D M G : BasedDatum.{0,0,0}} (X : DiagramFixedLattice D M G)
  {K : Type} [Field K] (ε : M.X →+ Additive Kˣ) (s : D.Y →+ Additive ℂˣ)

namespace DiagramFixedLattice

/-- The ambient endoscopic pairs on the quotient torus, before testing the element. -/
def endoscopicPairs : Set (M.X × M.Y) :=
  {p | ∃ o : DiagramRootOrbit X.toral, o.First (0 : M.X →+ Additive ℂˣ) s p.1 ∧
    p.2 = (if o.dualNorm s = 1 then 1 else 2 : ℕ) • X.π (D.datum.coroot o.α)}

theorem first_cut (o : DiagramRootOrbit X.toral) (χ : M.X) :
    o.First ε s χ ↔ o.First (0 : M.X →+ Additive ℂˣ) s χ ∧ (ε χ).toMul = 1 := by
  have one (x : M.X) : ((ε x).toMul : K) = 1 ↔ (ε x).toMul = 1 := by
    rw [← Units.val_inj, Units.val_one]
  have double (x : M.X) : (ε (2 • x)).toMul = 1 ↔
      ((ε x).toMul : K) = 1 ∨ ((ε x).toMul : K) = -1 := by
    rw [map_nsmul, toMul_nsmul, ← Units.val_inj, Units.val_pow_eq_pow_val,
      Units.val_one, sq_eq_one_iff]
  unfold DiagramRootOrbit.First
  constructor
  · rintro (⟨h, rfl, ha⟩ | ⟨hm, hd, rfl, h⟩)
    · exact ⟨.inl ⟨rfl, rfl, ha⟩, (one _).mp h⟩
    · exact ⟨.inr ⟨hm, hd, rfl, .inl rfl⟩, (double o.χ).mpr h⟩
  · rintro ⟨(⟨_, rfl, ha⟩ | ⟨hm, hd, rfl, _⟩), h⟩
    · exact .inl ⟨(one _).mpr h, rfl, ha⟩
    · exact .inr ⟨hm, hd, rfl, (double o.χ).mp h⟩

theorem firstPairs_iff_cut : X.FirstPairs ε s ↔
    Set.range (fun i => (M.datum.root i, M.datum.coroot i)) =
      {p ∈ X.endoscopicPairs s | (ε p.1).toMul = 1} := by
  unfold FirstPairs
  apply iff_of_eq
  congr 1
  apply Set.ext
  intro p
  simp only [endoscopicPairs, Set.mem_ofPred_eq, X.first_cut ε s]
  constructor
  · rintro ⟨o, ⟨ho, hv⟩, hc⟩
    exact ⟨⟨o, ho, hc⟩, hv⟩
  · rintro ⟨⟨o, ho, hc⟩, hv⟩
    exact ⟨o, ⟨ho, hv⟩, hc⟩

end DiagramFixedLattice

namespace DiagramEndoscopicCut

variable {L : Type} [Field L] {H C : GroupScheme (Spec (CommRingCat.of L))}
  [IsAffineHom H.X.hom] [IsAffineHom C.X.hom]

/-- Inclusion of the open identity component preserves the tangent image. -/
theorem fixed_range {a : Aut H} {p : C ⟶ H} (hp : IsConnectedFixed a p) :
    (endomorphismFixedSubgroup a.asIso.hom).lie L = LinearMap.range (Lie.targetMapLinear p L) := by
  obtain ⟨_, B, c, j, hrep, hopen, rfl⟩ := hp
  have : IsClosedImmersion c.hom.hom.left :=
    hrep.isClosedSubgroup_of_isClosedRepresentable
      (endomorphismFixedSubgroup_isClosedRepresentable a.asIso.hom)
  let : IsAffineHom B.X.hom := by
    have h : IsAffineHom (c.hom.hom.left ≫ H.X.hom) := inferInstance
    simpa only [Over.w] using h
  rw [SubgroupFunctor.lie_eq_range _ L c hrep, Lie.targetMapLinear_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (Lie.targetMapLinear_surjective_of_smooth j L inferInstance),
    Submodule.map_top]

variable {T : CommGroupScheme (Spec (CommRingCat.of L))}

/-- On a common split maximal torus the ordinary connected centralizer inherits
exactly the ambient pairs whose root takes value one. -/
theorem inner_pairs (hH : IsConnectedReductive H) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ H) (hi : IsMaximalTorus i) (t : T.toGrp ⟶ C) (p : C ⟶ H)
    (ht : t ≫ p = i) (u : rationalPoints T.toGrp) {a : Aut H} (hp : IsConnectedFixed a p)
    (ha : a.asIso.hom = (H.innerIso (rationalPoints.map i u)).hom)
    {I J : Type} {P : RootDatum I (characterLattice T) (cocharacterLattice T)}
    {R : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hP : IsRootDatumOf i P) (hR : IsRootDatumOf t R) :
    Set.range (fun j => (R.root j, R.coroot j)) =
      {q ∈ Set.range (fun k => (P.root k, P.coroot k)) |
        Lie.characterValue q.1 (rationalCoeffEquiv L T.toGrp u) = 1} := by
  have : Mono p.hom.hom := hp.mono_hom
  have := hH.smooth
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Finite (weylImage i) := splitTorusWeylImageFinite L H T hT i hi.2.1
  have he : H.pointCentralizer (u ≫ i.hom.hom) = endomorphismFixedSubgroup a.asIso.hom := by
    rw [ha]
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
    rw [mem_pointCentralizer, mem_endomorphismFixedSubgroup, comp_innerIso_hom,
      mul_inv_eq_iff_eq_mul]
    exact eq_comm
  have hr := Ngo.DualCentralizer.root_support i u p t ht (by rw [he, fixed_range hp])
  rw [← hR.2.1, ← hP.2.1] at hr
  have hu : rationalCoeffEquiv L T.toGrp u = toUnit _ ≫ u := by
    change _ ≫ u = _
    exact congrArg (fun v => v ≫ u) (toUnit_unique _ _)
  rw [hu]
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    have hj : R.root j ∈ {χ ∈ Set.range P.root | u ≫ (CommGroupScheme.groupHom χ).hom.hom = 1} := by
      rw [← hr]
      exact ⟨j, rfl⟩
    obtain ⟨⟨k, hk⟩, hv⟩ := hj
    exact ⟨⟨k, Prod.ext hk (hP.coroot_eq_of_comp_of_finite_weylImage i t p ht hR hk)⟩,
      (Ngo.DualCentralizer.value_eq_one u _).mpr hv⟩
  · rintro _ ⟨⟨k, rfl⟩, hv⟩
    have hk : P.root k ∈ Set.range R.root := by
      rw [hr]
      exact ⟨⟨k, rfl⟩, (Ngo.DualCentralizer.value_eq_one u _).mp hv⟩
    obtain ⟨j, hj⟩ := hk
    exact ⟨j, Prod.ext hj (hP.coroot_eq_of_comp_of_finite_weylImage i t p ht hR hj.symm).symm⟩

end DiagramEndoscopicCut
end Langlands.Endoscopy.Weighted
