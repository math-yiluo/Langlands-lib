import Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction

/-! # Centralizers along a norm chart with fixed conjugators -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open private NormChart.pull_regular from Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap
open private NormChart.sourceT_of_conj from Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
open private LeviDescent.fixed_comap from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
open private adjointAt_geometric from Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H}

local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

/-- Two matches with common conjugators and possibly different torus parameters. -/
def NormData.SameConjugators (N : NormData α θ) (δ ε : rationalPoints H)
    (p q : rationalPoints G) : Prop :=
  ∃ x y t r,
    (rationalTwist (geometricTwist α)).conj x (N.chart.sourceT t * N.chart.e) = up G p ∧
    (rationalTwist (geometricTwist θ)).conj y
      (N.chart.targetT (N.chart.ξPoints t) * N.chart.e') = up H δ ∧
    (rationalTwist (geometricTwist α)).conj x (N.chart.sourceT r * N.chart.e) = up G q ∧
    (rationalTwist (geometricTwist θ)).conj y
      (N.chart.targetT (N.chart.ξPoints r) * N.chart.e') = up H ε

open TwistedTransferFactor in
theorem NormData.SameConjugators.of_diagrams {J : GroupScheme (Spec (CommRingCat.of F))}
    {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ} {p q : N.Pairs E}
    (D : GeometricDatum.Diagram N E p) (D' : GeometricDatum.Diagram N E q)
    (hx : D.x = D'.x) (hy : D.y = D'.y) :
    N.SameConjugators (E.project p.val.1.val) (E.project q.val.1.val) p.val.2 q.val.2 := by
  exact ⟨D.x, D.y, D.t, D'.t, D.source, D.target, hx.symm ▸ D'.source, hy.symm ▸ D'.target⟩

namespace NormChart
variable (C : NormChart α θ) (t r : rationalPoints C.P.torus.toGrp)

private theorem fixed_source_le (m : RegularModel α (C.sourceT t * C.e)) :
    endomorphismFixedSubgroup (adjointAt α (C.sourceT t * C.e)).hom ≤
      endomorphismFixedSubgroup (adjointAt α (C.sourceT r * C.e)).hom := by
  intro U z hz
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp (C.fixed_le_sourceT t m U hz)
  rw [mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom, C.torus_square] at hz ⊢
  exact hz

private theorem fixed_target_eq [CharZero F] [IsAlgClosed F] (w : C.WeylCompatibility)
    (m : RegularModel α (C.sourceT t * C.e)) :
    endomorphismFixedSubgroup (adjointAt θ (C.targetT (C.ξPoints t) * C.e')).hom =
      SubgroupFunctor.range C.Q.inclusion := by
  have h : (adjointAt θ (C.targetT (C.ξPoints t) * C.e')).hom =
      (H.innerIso (C.targetT (C.ξPoints t))).hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_mul_hom, ← Category.assoc]
    change (adjointAt θ C.e').hom ≫ _ = _
    rw [C.central, Iso.refl_hom, Category.id_comp]
  rw [h, C.targetCentralizer t w m]
  refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
  rw [mem_endomorphismFixedSubgroup, mem_pointCentralizer, comp_innerIso_hom,
    mul_inv_eq_iff_eq_mul]
  exact eq_comm

end NormChart

omit [IsAffineHom G.X.hom] in
private theorem fixed_conj_eq (x : rationalPoints G) {a b : rationalPoints G}
    (h : endomorphismFixedSubgroup (adjointAt α a).hom =
      endomorphismFixedSubgroup (adjointAt α b).hom) :
    endomorphismFixedSubgroup (adjointAt α ((rationalTwist α).conj x a)).hom =
      endomorphismFixedSubgroup (adjointAt α ((rationalTwist α).conj x b)).hom := by
  rw [← LeviDescent.fixed_comap (G.innerIso x) _ _ (adjointAt_conj α x a).symm, h,
    LeviDescent.fixed_comap (G.innerIso x) _ _ (adjointAt_conj α x b).symm]

omit [IsAffineHom G.X.hom] in
private theorem fixed_descend {p q : rationalPoints G} (m : SemisimpleModel α p)
    (n : SemisimpleModel α q)
    (h : endomorphismFixedSubgroup (adjointAt (geometricTwist α) (up G p)).hom =
      endomorphismFixedSubgroup (adjointAt (geometricTwist α) (up G q)).hom) :
    endomorphismFixedSubgroup (adjointAt α p).hom =
      endomorphismFixedSubgroup (adjointAt α q).hom := by
  apply SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq (toAlgebraicClosure F)
    m.represents n.represents
  rw [adjointAt_geometric, adjointAt_geometric,
    FiniteOrderFixed.endomorphismFixedSubgroup_baseChange,
    FiniteOrderFixed.endomorphismFixedSubgroup_baseChange] at h
  exact h

omit [IsAffineHom G.X.hom] in
private theorem centralizer_iff_fixed (p z : rationalPoints G) :
    z ∈ (rationalTwist α).centralizer p ↔
      z ∈ (endomorphismFixedSubgroup (adjointAt α p).hom).carrier (Over.mk (𝟙 _)) := by
  rw [mem_endomorphismFixedSubgroup]
  change (rationalTwist α).conj z p = p ↔ rationalPoints.map (adjointAt α p).hom z = z
  have h := conj_at_origin α p z 1
  rw [one_mul, mul_one] at h
  rw [h, mul_eq_right, inv_mul_eq_one, eq_comm]

namespace NormData.SameConjugators
variable [CharZero F] {N : NormData α θ} {δ ε : rationalPoints H} {p q : rationalPoints G}
  (h : N.SameConjugators δ ε p q) (m : RegularModel α p) (n : RegularModel α q)
include h m n

omit [CharZero F] in
theorem fixed_source : endomorphismFixedSubgroup (adjointAt α p).hom =
    endomorphismFixedSubgroup (adjointAt α q).hom := by
  obtain ⟨x, y, t, r, hp, _, hq, _⟩ := h
  obtain ⟨mp⟩ := m.geometric
  obtain ⟨mq⟩ := n.geometric
  obtain ⟨mt⟩ := NormChart.pull_regular N.chart t _ _ mp hp
  obtain ⟨mr⟩ := NormChart.pull_regular N.chart r _ _ mq hq
  apply fixed_descend m.toSemisimpleModel n.toSemisimpleModel
  rw [← hp, ← hq]
  exact fixed_conj_eq x (le_antisymm (N.chart.fixed_source_le t r mt)
    (N.chart.fixed_source_le r t mr))

theorem fixed_target (a : SemisimpleModel θ δ) (b : SemisimpleModel θ ε) :
    endomorphismFixedSubgroup (adjointAt θ δ).hom =
      endomorphismFixedSubgroup (adjointAt θ ε).hom := by
  obtain ⟨x, y, t, r, hp, hδ, hq, hε⟩ := h
  obtain ⟨mp⟩ := m.geometric
  obtain ⟨mq⟩ := n.geometric
  obtain ⟨mt⟩ := NormChart.pull_regular N.chart t _ _ mp hp
  obtain ⟨mr⟩ := NormChart.pull_regular N.chart r _ _ mq hq
  apply fixed_descend a b
  rw [← hδ, ← hε]
  exact fixed_conj_eq y ((N.chart.fixed_target_eq t N.weyl mt).trans
    (N.chart.fixed_target_eq r N.weyl mr).symm)

omit [CharZero F] in
theorem centralizer : (rationalTwist α).centralizer p = (rationalTwist α).centralizer q := by
  ext z
  rw [centralizer_iff_fixed, centralizer_iff_fixed, h.fixed_source m n]

omit [CharZero F] in
theorem neutral_source : neutralPoints m.i = neutralPoints n.i := by
  exact neutralPoints_eq_of_isRepresentedBy m.represents (by rw [h.fixed_source m n]; exact n.represents)

theorem neutral_target (a : SemisimpleModel θ δ) (b : SemisimpleModel θ ε) :
    neutralPoints a.i = neutralPoints b.i := by
  exact neutralPoints_eq_of_isRepresentedBy a.represents
    (by rw [h.fixed_target m n a b]; exact b.represents)

/-- At a common stabilizer element the two rational correspondences give the same value. -/
theorem value {z : rationalPoints G} (hz : z ∈ (rationalTwist α).centralizer p)
    {v w : rationalPoints H} (hv : N.CentralizerPair δ p z v) (hw : N.CentralizerPair ε q z w) :
    v = w := by
  obtain ⟨x, y, t, r, hp, hδ, hq, hε⟩ := h
  obtain ⟨mp⟩ := m.geometric
  obtain ⟨mq⟩ := n.geometric
  obtain ⟨mt⟩ := NormChart.pull_regular N.chart t _ _ mp hp
  change (rationalTwist α).conj z p = p at hz
  have hz' := StableRepresentatives.conj_ext α z p
  rw [hz, rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at hz'
  have hc : (rationalTwist (geometricTwist α)).conj (x * up G z * x⁻¹)
      (N.chart.sourceT t * N.chart.e) = N.chart.sourceT t * N.chart.e := by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, hp, ← hz', ← hp,
      ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one]
  obtain ⟨s, hs⟩ := NormChart.sourceT_of_conj N.chart t mt _ hc
  let d := y⁻¹ * N.chart.targetT (N.chart.ξPoints s) * y
  have hd : y * d * y⁻¹ = N.chart.targetT (N.chart.ξPoints s) := by unfold d; group
  have e : up H v = d := NormChart.CentralizerPair.unique N.weyl mp hv
    ⟨t, x, y, hp, hδ, s, hs.symm, hd⟩
  have e' : up H w = d := NormChart.CentralizerPair.unique N.weyl mq hw
    ⟨r, x, y, hq, hε, s, hs.symm, hd⟩
  apply StableRepresentatives.ext_injective
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint]
  exact e.trans e'.symm

end NormData.SameConjugators
end Langlands.Endoscopy.SimultaneousTransfer
