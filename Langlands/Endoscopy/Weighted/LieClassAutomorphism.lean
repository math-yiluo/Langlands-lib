import Langlands.Endoscopy.Weighted.LieTermTransport
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Haar transport for a change of representative after an automorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData

open MulAction MeasureTheory QuotientIntegration
open scoped ENNReal

variable {F : Type*} [Field F] (D : LieSumData F) (i j : D.C)

/-- Data before passing to the centralizer quotient. An automorphism
    preserving the level and the test lattice is followed by a rational
    change of representative. -/
structure ClassAutomorphism where
  α : D.G ≃ₜ* D.G
  e : D.L ≃ₗ⁅F⁆ D.L
  equivariant : ∀ g : D.G, ∀ y : D.L, e (g • y) = α g • e y
  level : Set D.G
  measurable : MeasurableSet level
  mass : D.dg level = 1
  preserves : α ⁻¹' level = level
  lattice : ∀ y, e y ∈ D.U ↔ y ∈ D.U
  r : D.G
  rational : ∃ a : D.L ≃ₗ⁅F⁆ D.L, ∀ y : D.L, a y = r • y
  point : r • e (D.point i) = D.point j
  vertices : ∀ g : D.G, ∃ t, ∀ p,
    D.Y j (Quotient.mk _ (r * α g)) p = t + D.Y i (Quotient.mk _ g) p

namespace ClassAutomorphism

variable {D i j} (B : D.ClassAutomorphism i j)

/-- The combined group automorphism carrying the stabilizers onto
    one another. The right factor disappears by quotient translation. -/
def conjugate : D.G ≃ₜ* D.G where
  toMulEquiv := B.α.toMulEquiv.trans (MulAut.conj B.r)
  continuous_toFun := by
    change Continuous fun g => B.r * B.α g * B.r⁻¹
    fun_prop
  continuous_invFun := by
    change Continuous fun g => B.α.symm (B.r⁻¹ * g * B.r)
    fun_prop

theorem mem (g : D.G) :
    B.conjugate g ∈ stabilizer D.G (D.point j) ↔ g ∈ stabilizer D.G (D.point i) := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← B.point]
  change (B.r * B.α g * B.r⁻¹) • (B.r • B.e (D.point i)) = _ ↔ _
  rw [mul_smul, inv_smul_smul, mul_smul, ← B.equivariant]
  exact (MulAction.injective B.r).eq_iff.trans B.e.injective.eq_iff

def onStabilizer : stabilizer D.G (D.point i) ≃ₜ* stabilizer D.G (D.point j) :=
  subgroupContinuousMulEquiv B.conjugate _ _ B.mem

def onQuotient : LeftQuotient (stabilizer D.G (D.point i)) ≃ₜ
    LeftQuotient (stabilizer D.G (D.point j)) :=
  Homeomorph.Quotient.congr B.conjugate.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ _ ↔ B.conjugate y * (B.conjugate x)⁻¹ ∈ _
    rw [← map_inv, ← map_mul, B.mem])

def move : LeftQuotient (stabilizer D.G (D.point i)) ≃ᵐ
    LeftQuotient (stabilizer D.G (D.point j)) :=
  (B.onQuotient.trans (rightTranslate _ B.r)).toMeasurableEquiv

theorem move_mk (g : D.G) : B.move (Quotient.mk _ g) = Quotient.mk _ (B.r * B.α g) := by
  change Quotient.mk _ (B.r * B.α g * B.r⁻¹ * B.r) = _
  rw [inv_mul_cancel_right]

variable [SecondCountableTopology D.G]

theorem map_haar : D.dg.map B.α = D.dg := by
  have : (D.dg.map B.α).IsHaarMeasure := B.α.isHaarMeasure_map D.dg
  have he := Measure.isMulLeftInvariant_eq_smul (D.dg.map B.α) D.dg
  have hm := congrArg (fun μ : Measure D.G => μ B.level) he
  have ha : Measurable B.α := B.α.continuous.measurable
  simp only [Measure.map_apply ha B.measurable, B.preserves, B.mass,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hm
  have h : Measure.haarScalarFactor (D.dg.map B.α) D.dg = 1 := ENNReal.coe_eq_one.mp hm.symm
  rw [he, h, one_smul]

variable [D.dg.IsMulRightInvariant] (m : D.Measures)

theorem map_conjugate : D.dg.map B.conjugate = D.dg := by
  have ha : Measurable B.α := B.α.continuous.measurable
  change D.dg.map ((· * B.r⁻¹) ∘ ((B.r * ·) ∘ B.α)) = D.dg
  rw [← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp ha),
    ← Measure.map_map (measurable_const_mul _) ha,
    B.map_haar, map_mul_left_eq_self, map_mul_right_eq_self]

theorem preserves_measure (h : (m.dt i).map B.onStabilizer = m.dt j) :
    MeasurePreserving B.move (m.ν i) (m.ν j) := by
  have hp := isCompatible_map_equiv B.conjugate _ _ B.onStabilizer (fun _ => rfl)
    B.onQuotient (fun _ => rfl) D.dg (m.dt i) (m.ν i) (m.compatible i)
  simp only [B.map_conjugate, h] at hp
  have hm : MeasurePreserving B.onQuotient (m.ν i) (m.ν j) :=
    ⟨B.onQuotient.continuous.measurable, hp.unique (D.closed j) (m.compatible j)⟩
  exact ((m.compatible j).right_invariant B.r).comp hm

def transport (h : (m.dt i).map B.onStabilizer = m.dt j) : D.TermTransport m i j where
  α := B.α.toMulEquiv
  e := B.e
  equivariant := B.equivariant
  lattice := B.lattice
  r := B.r
  rational := B.rational
  point := B.point
  E := B.move
  quotient := B.move_mk
  measure := B.preserves_measure m h
  vertices := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g => rw [B.move_mk]; exact B.vertices g

variable [T2Space D.G]

omit [D.dg.IsMulRightInvariant] in
theorem map_standard (h : m.Standard) : (m.dt i).map B.onStabilizer = m.dt j := by
  have : LocallyCompactSpace (stabilizer D.G (D.point j)) :=
    (D.closed j).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (stabilizer D.G (D.point j)) :=
    (D.closed j).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  exact (measurePreserving_of_largestCompact B.onStabilizer _ _ (h i) (h j)).map_eq

def ofStandard (h : m.Standard) : D.TermTransport m i j :=
  B.transport m (B.map_standard m h)

end ClassAutomorphism
end Langlands.Endoscopy.Weighted.LieSumData
