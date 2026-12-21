import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi

open Langlands.GroupScheme
open scoped PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

/-- Inverse conjugation carries the rational twisted Levi into itself. -/
def preserves (g : rationalPoints X.G) : Prop :=
  ∀ y, ∃ v, L.L.chart.j v = (rationalTwist X.α).conj g (L.L.chart.j y)

private theorem preserves_mul {g h : rationalPoints X.G}
    (hg : L.preserves g) (hh : L.preserves h) : L.preserves (g * h) := by
  intro y
  obtain ⟨z, hz⟩ := hg y
  obtain ⟨v, hv⟩ := hh z
  exact ⟨v, by rw [hv, hz, TwistedSpace.conj_mul]⟩

/-- The setwise stabilizer of the twisted Levi on rational points. -/
def rationalNormalizer : Subgroup (rationalPoints X.G) where
  carrier := {g | L.preserves g ∧ L.preserves g⁻¹}
  one_mem' := by
    have h : L.preserves 1 := fun y => ⟨y, (ParabolicChart.conj_one _ _).symm⟩
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨L.preserves_mul hg.1 hh.1, by rw [mul_inv_rev]; exact L.preserves_mul hh.2 hg.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem levi_mem (x : rationalPoints M.G) : L.L.chart.i x ∈ L.rationalNormalizer := by
  have h (m : rationalPoints M.G) : L.preserves (L.L.chart.i m) :=
    fun y => ⟨_, L.L.j_conj m y⟩
  exact ⟨h x, by rw [← map_inv]; exact h _⟩

variable (n : L.rationalNormalizer)

private def move (y : rationalPoints M.G) : rationalPoints M.G :=
  Classical.choose (n.property.1 y)

private theorem move_spec (y : rationalPoints M.G) :
    L.L.chart.j (L.move n y) = (rationalTwist X.α).conj n.val (L.L.chart.j y) :=
  Classical.choose_spec (n.property.1 y)

private theorem continuous_of_chart {G P H Q : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [MeasurableSpace G]
    [TopologicalSpace H] [TopologicalSpace Q] {T : TwistedSpace G P} {S : TwistedSpace H Q}
    (C : ParabolicChart T S) (g : G) (f : Q → Q) (hf : ∀ y, C.j (f y) = T.conj g (C.j y)) :
    Continuous f := by
  have h : Continuous fun y => (f y, (1 : C.U)) := by
    apply C.product.isEmbedding.continuous_iff.mpr
    change Continuous (fun y => T.right (C.j (f y)) 1)
    simp only [T.right_one, hf]
    have k : Continuous fun y => (g, C.j y) := continuous_const.prodMk C.continuous_j
    exact (ParabolicChart.continuous_conj T C.ambient).comp k
  exact continuous_fst.comp h

private theorem move_continuous : Continuous (L.move n) :=
  continuous_of_chart L.L.chart n.val (L.move n) (L.move_spec n)

/-- Inverse conjugation on the twisted Levi in its chosen coordinates. -/
def twistedMap : rationalPoints M.G ≃ₜ rationalPoints M.G where
  toFun := L.move n
  invFun := L.move n⁻¹
  left_inv y := by
    apply L.L.j_injective
    rw [move_spec, move_spec, ← TwistedSpace.conj_mul, Subgroup.coe_inv, mul_inv_cancel,
      ParabolicChart.conj_one]
  right_inv y := by
    apply L.L.j_injective
    rw [move_spec, move_spec, ← TwistedSpace.conj_mul, Subgroup.coe_inv, inv_mul_cancel,
      ParabolicChart.conj_one]
  continuous_toFun := L.move_continuous n
  continuous_invFun := L.move_continuous n⁻¹

theorem twistedMap_spec (y : rationalPoints M.G) :
    L.L.chart.j (L.twistedMap n y) = (rationalTwist X.α).conj n.val (L.L.chart.j y) :=
  L.move_spec n y

private def linearPart (x : rationalPoints M.G) : rationalPoints M.G :=
  L.twistedMap n x * (L.twistedMap n 1)⁻¹

private theorem linearPart_spec (x : rationalPoints M.G) :
    L.L.chart.i (L.linearPart n x) = n.val⁻¹ * L.L.chart.i x * n.val := by
  have h (m : rationalPoints M.G) :
      L.L.chart.i (L.twistedMap n m) * L.L.z =
        n.val⁻¹ * (L.L.chart.i m * L.L.z) * rationalPoints.mapEquiv X.α n.val := by
    rw [← L.L.origin, L.twistedMap_spec, ← L.L.origin]
    rfl
  have k := h 1
  rw [map_one L.L.chart.i, one_mul] at k
  rw [linearPart, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  apply mul_right_cancel (b := L.L.z)
  rw [h, mul_assoc _ (L.L.chart.i (L.twistedMap n 1)), k]
  group

private theorem linearPart_continuous : Continuous (L.linearPart n) :=
  (L.twistedMap n).continuous.mul continuous_const

/-- Ordinary conjugation on the Levi group recovered from the twisted action. -/
def groupMap : rationalPoints M.G ≃ₜ* rationalPoints M.G where
  toFun := L.linearPart n
  invFun := L.linearPart n⁻¹
  left_inv x := by
    apply L.L.chart.inj
    rw [linearPart_spec, linearPart_spec, Subgroup.coe_inv]
    group
  right_inv x := by
    apply L.L.chart.inj
    rw [linearPart_spec, linearPart_spec, Subgroup.coe_inv]
    group
  map_mul' x y := by
    apply L.L.chart.inj
    rw [linearPart_spec, map_mul, map_mul, linearPart_spec, linearPart_spec]
    group
  continuous_toFun := L.linearPart_continuous n
  continuous_invFun := L.linearPart_continuous n⁻¹

theorem groupMap_spec (x : rationalPoints M.G) :
    L.L.chart.i (L.groupMap n x) = n.val⁻¹ * L.L.chart.i x * n.val :=
  L.linearPart_spec n x

/-- The image of the Levi group inside the rational normalizer. -/
def inside : Subgroup L.rationalNormalizer :=
  L.L.chart.i.toMonoidHom.range.comap L.rationalNormalizer.subtype

instance inside_normal : L.inside.Normal where
  conj_mem x hx g := by
    obtain ⟨m, hm⟩ := hx
    change L.L.chart.i m = x.val at hm
    refine ⟨L.groupMap g⁻¹ m, ?_⟩
    change L.L.chart.i (L.groupMap g⁻¹ m) = g.val * x.val * g.val⁻¹
    rw [L.groupMap_spec, Subgroup.coe_inv, inv_inv, hm]

/-- The Weyl group of the rational twisted chart. -/
abbrev Weyl := L.rationalNormalizer ⧸ L.inside

end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
