import Langlands.Endoscopy.Weighted.RowIdentification
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.Endoscopy.Weighted.QuotientUnitTransport

/-! # Changing the presentation of a standard Lie integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData

open MulAction MeasureTheory QuotientIntegration

universe u a b i j k a' b' i' j' k'
variable {F : Type u} [Field F] (D : LieSumData.{u,a,b,i,j,k} F)
    (E : LieSumData.{u,a',b',i',j',k'} F)

/-- Point group and Lie algebra coordinates for one rational class. The
integral subgroups correspond under the group isomorphism, before the
class-dependent correction of the representative. -/
structure StandardChart (c : D.C) (d : E.C) where
  group : D.G ≃ₜ* E.G
  lie : D.L ≃ₗ⁅F⁆ E.L
  action : ∀ g : D.G, ∀ v : D.L, lie (g • v) = group g • lie v
  lattice : ∀ v, lie v ∈ E.U ↔ v ∈ D.U
  unit : Set E.G
  measurable : MeasurableSet unit
  source : D.dg (group ⁻¹' unit) = 1
  target : E.dg unit = 1
  r : E.G
  rational : ∃ f : E.L ≃ₗ⁅F⁆ E.L, ∀ v, f v = r • v
  point : r • lie (D.point c) = E.point d

namespace StandardChart

variable {D E} {c : D.C} {d : E.C} (T : D.StandardChart E c d)

def conjugate : D.G ≃ₜ* E.G where
  toMulEquiv := T.group.toMulEquiv.trans (MulAut.conj T.r)
  continuous_toFun := by
    change Continuous fun g => T.r * T.group g * T.r⁻¹
    fun_prop
  continuous_invFun := by
    change Continuous fun g => T.group.symm (T.r⁻¹ * g * T.r)
    fun_prop

theorem mem (g : D.G) :
    T.conjugate g ∈ stabilizer E.G (E.point d) ↔ g ∈ stabilizer D.G (D.point c) := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← T.point]
  change (T.r * T.group g * T.r⁻¹) • (T.r • T.lie (D.point c)) = _ ↔ _
  rw [mul_smul, inv_smul_smul, mul_smul, ← T.action]
  exact (MulAction.injective T.r).eq_iff.trans T.lie.injective.eq_iff

/-- Left multiplication by the correcting element is conjugation followed by
right translation on the quotient. -/
def move : LeftQuotient (stabilizer D.G (D.point c)) ≃ᵐ
    LeftQuotient (stabilizer E.G (E.point d)) :=
  ((unitQuotientEquiv T.conjugate T.mem).trans (rightTranslate _ T.r)).toMeasurableEquiv

theorem move_mk (g : D.G) :
    T.move (Quotient.mk _ g) = Quotient.mk _ (T.r * T.group g) := by
  change Quotient.mk _ (T.r * T.group g * T.r⁻¹ * T.r) = _
  rw [inv_mul_cancel_right]

variable [SecondCountableTopology E.G] [E.dg.IsMulRightInvariant]

theorem map_conjugate : D.dg.map T.conjugate = E.dg := by
  have hg := map_haar_of_unit_mul T.group D.dg E.dg T.unit T.measurable 1
    (by rw [T.source, one_mul]) (by rw [T.target, one_mul])
  have ha : Measurable T.group := T.group.continuous.measurable
  change D.dg.map ((· * T.r⁻¹) ∘ ((T.r * ·) ∘ T.group)) = E.dg
  rw [← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp ha),
    ← Measure.map_map (measurable_const_mul _) ha, hg, map_mul_left_eq_self,
    map_mul_right_eq_self]

variable [T2Space E.G] {m : D.Measures} {n : E.Measures}

theorem preserves (hm : m.Standard) (hn : n.Standard) :
    MeasurePreserving T.move (m.ν c) (n.ν d) := by
  let H := stabilizer E.G (E.point d)
  let : LocallyCompactSpace H := (E.closed d).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (E.closed d).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let f := subgroupContinuousMulEquiv T.conjugate _ _ T.mem
  let q := unitQuotientEquiv T.conjugate T.mem
  have he := measurePreserving_of_largestCompact f (m.dt c) (n.dt d) (hm c) (hn d)
  have hp := isCompatible_map_equiv T.conjugate _ _ f (fun _ => rfl) q (fun _ => rfl)
    D.dg (m.dt c) (m.ν c) (m.compatible c)
  simp only [T.map_conjugate, he.map_eq] at hp
  have hq : MeasurePreserving q (m.ν c) (n.ν d) :=
    ⟨q.continuous.measurable, hp.unique (E.closed d) (n.compatible d)⟩
  exact ((n.compatible d).right_invariant T.r).comp hq

/-- Vertex ranges suffice. The matching does not have to preserve the
indexing or the choice of origin for the local height vertices. -/
def coordinates (hm : m.Standard) (hn : n.Standard)
    (p : D.V ≃ₗ[ℝ] E.V) (hp : E.μ = D.μ.map p)
    (hv : ∀ g : D.G, ∃ u, Set.range (E.Y d (Quotient.mk _ (T.r * T.group g))) =
      Set.range (fun i => u + p (D.Y c (Quotient.mk _ g) i))) :
    LieDescentRow.Coordinates ⟨D, m, fun _ => 1, 1⟩ ⟨E, n, fun _ => 1, 1⟩ c d where
  group := T.group.toMulEquiv
  lie := T.lie
  action := T.action
  lattice := T.lattice
  r := T.r
  rational := T.rational
  point := T.point
  E := T.move
  quotient := T.move_mk
  measure := T.preserves hm hn
  realMap := p
  volume := hp
  vertices := by
    intro x
    induction x using Quotient.inductionOn with
    | _ g => rw [T.move_mk]; exact hv g

end StandardChart
end Langlands.Endoscopy.Weighted.LieSumData
