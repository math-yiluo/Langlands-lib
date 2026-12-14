import Langlands.Shimura.Unitary.UnitaryChartConjugacy
import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula UnitaryFundamentalLemma
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  {gamma : UnitaryPoints p D}

/-- The rational conjugacy condition in the chart describes the ordinary stable class. -/
theorem mem_chartStableSet_iff (hreg : IsUnitaryRegularSemisimple c gamma)
    (x : UnitaryPoints p D) :
    x ∈ conjugateStableSet (chartUnit c) (chartUnit c gamma) ↔ IsUnitaryStablyConjugate gamma x := by
  rw [isUnitaryStablyConjugate_iff_chartConjugate c hreg]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [MulAut.conj_apply, inv_inv, hg]⟩
  · rintro ⟨h, hh⟩
    exact ⟨h⁻¹, by rw [inv_inv, ← hh, MulAut.conj_apply]⟩

/-- Use the same ordinary representatives for the geometric stable class. -/
def chartStableRepresentatives (hreg : IsUnitaryRegularSemisimple c gamma)
    (r : ConjugacyRepresentatives (MonoidHom.id (UnitaryPoints p D))
      (conjugateStableSet (chartUnit c) (chartUnit c gamma))) :
    ConjugacyRepresentatives (MonoidHom.id (UnitaryPoints p D))
      {x | IsUnitaryStablyConjugate gamma x} where
  count := r.count
  rep i := ⟨r.rep i, (mem_chartStableSet_iff c hreg _).1 (r.rep i).2⟩
  covers x := r.covers ⟨x, (mem_chartStableSet_iff c hreg _).2 x.2⟩
  distinct := r.distinct

/-- Representatives in the exact norm fibre cover the twisted classes over the entire
geometric stable class. -/
def chartNormRepresentatives (hreg : IsUnitaryRegularSemisimple c gamma)
    (hθ : ∀ g, chartTwist c (chartTwist c g) = g)
    (r : ConjugacyRepresentatives (chartTwist c)
      (twistedNormFibre (chartTwist c) (chartUnit c gamma))) :
    ConjugacyRepresentatives (chartTwist c) {δ | IsUnitaryNormOf c gamma δ} where
  count := r.count
  rep i := ⟨r.rep i, (isUnitaryNormOf_iff_chartConjugate c hreg _).2
    ⟨1, by rw [map_one, MulAut.one_apply]; exact Eq.symm (r.rep i).2⟩⟩
  covers x := by
    obtain ⟨h, hh⟩ := (isUnitaryNormOf_iff_chartConjugate c hreg _).1 x.2
    let y := twistedConj (chartTwist c) h x.val
    have hy : y ∈ twistedNormFibre (chartTwist c) (chartUnit c gamma) := by
      change y * chartTwist c y = chartUnit c gamma
      have he : x.val * chartTwist c x.val = h * chartUnit c gamma * h⁻¹ := hh.symm
      dsimp only [y, twistedConj]
      rw [map_mul, map_mul, map_inv, hθ]
      calc
        _ = h⁻¹ * (x.val * chartTwist c x.val) * h := by group
        _ = _ := by rw [he]; group
    obtain ⟨i, hi⟩ := r.covers ⟨y, hy⟩
    exact ⟨i, hi.trans (IsTwistedConjugate.symm ⟨h, Subgroup.mem_top _, rfl⟩)⟩
  distinct := r.distinct

end Langlands.Shimura.HarrisClozel
