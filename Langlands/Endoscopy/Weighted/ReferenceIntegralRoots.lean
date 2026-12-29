import Langlands.Endoscopy.Weighted.ReferenceContinuousValue
import Langlands.Endoscopy.Weighted.LeviFrameCalibration
import Langlands.Endoscopy.Weighted.DiagramCartanCover

/-! # Testing integral period evaluations on the adjoint torus -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal AbsoluteTorus IsWeilProjection LocalGalois.Separable groupCohomology
open scoped Classical
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F

private theorem unit_of_zpow {a : Ωˣ} {d : ℤ} (hn : d ≠ 0) (ha : a ^ d ∈ integralUnits F) :
    a ∈ integralUnits F := by
  have h : a ^ d.natAbs ∈ integralUnits F := by
    cases d with
    | ofNat n => simpa using ha
    | negSucc n => simpa using (integralUnits F).inv_mem ha
  change sepClosureValuation F (a ^ d.natAbs : Ωˣ).val = 1 at h
  rw [Units.val_pow_eq_pow_val,map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le (Int.natAbs_ne_zero.mpr hn)).mp h

variable {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}

/-- The distinguished period acts by the identity character. -/
theorem PhaseCoordinates.unit (c : PhaseCoordinates w) (h : χ c.period = MonoidHom.id Ωˣ)
    (k : w.ker) {a : Ωˣ} (ha : a ∈ integralUnits F) : χ k a ∈ integralUnits F := by
  obtain ⟨n,hn⟩ := c.logs.integral _ k.property
  have he : k = c.period ^ n := by
    apply Subtype.ext
    apply c.coord.injective
    apply Multiplicative.toAdd.injective
    rw [c.period_power]
    exact hn
  rw [he,map_zpow,h,MonoidHom.zpow_apply,MonoidHom.id_apply]
  exact (integralUnits F).zpow_mem ha n

variable {I M N : Type} [AddCommGroup M] [AddCommGroup N] [Fintype I]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair W (SeparableClosure F)ˣ ι} (C : PeriodChart Q P.E χ)

/-- Both tests use only simple root values of adjoint points. -/
structure PeriodChart.UnitRoots (b : Q.Base) (σ : W) : Prop where
  frobenius : ∀ i : b.support, C.geo.root i.val (C.g.π (P.x.1 σ)) ∈ integralUnits F
  point : ∀ i : b.support, C.geo.root i.val P.x.2 ∈ integralUnits F

namespace PeriodChart.UnitRoots
variable {C} {b : Q.Base} {σ : W} (u : C.UnitRoots b σ)
include u

/-- The adjugate gives nonzero powers of all the simple coroot coordinates. -/
theorem coordinates (t : b.flip.support → Ωˣ) (ht : C.geo.simpleProduct b.flip t = P.x.1 σ)
    (i : b.flip.support) : t i ∈ integralUnits F := by
  let A := simplePairing b.flip
  have hu (j : b.flip.support) : matrixPower A t j ∈ integralUnits F := by
    rw [← C.g.project_simple b.flip,ht]
    exact u.frobenius j
  have h : matrixPower A.adjugate (matrixPower A t) i ∈ integralUnits F := by
    exact Subgroup.prod_mem _ fun j _ => (integralUnits F).zpow_mem (hu j) _
  rw [matrixPower_mul,Matrix.adjugate_mul,matrixPower_smul] at h
  exact unit_of_zpow (simplePairing_det b.flip) h

/-- The two period maps take integral values for every period. -/
theorem integral (d : C.dual.Weights b) (c : PhaseCoordinates w)
    (hc : χ c.period = MonoidHom.id Ωˣ) : P.IntegralAt σ where
  left v := by
    obtain ⟨t,ht⟩ := C.g.simple_surjective b.flip (P.x.1 σ)
    rw [← ht,simpleProduct_apply,map_prod]
    refine Subgroup.prod_mem _ fun i _ => ?_
    rw [C.ev.left]
    exact c.unit hc _ (u.coordinates t ht i)
  right v := by
    obtain ⟨t,ht⟩ := C.ex.periods C.l d v
    rw [ht,map_prod,MonoidHom.finsetProd_apply]
    refine Subgroup.prod_mem _ fun i _ => ?_
    erw [C.ev.right i.val (t i) P.x.2]
    exact c.unit hc _ (u.point i)

end PeriodChart.UnitRoots
end Langlands.Endoscopy.Weighted.WeylCup
