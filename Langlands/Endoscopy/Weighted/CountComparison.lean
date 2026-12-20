import Langlands.Endoscopy.Weighted.LocalComparison
import Langlands.Endoscopy.Weighted.ChartDiscriminant
import Langlands.Endoscopy.Weighted.WeightedCount

/-! # Removing the common factors from the single-orbit comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie
open scoped CategoryTheory.MonObj ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
  {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
  {U : LocalLieFamily C e} {U' : LocalLieFamily C' e} {N : ℕ}
  {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
  {X : ToralPoint D P.tame.tameField} {Y : ToralPoint D Q.tame.tameField}
  (A : U.OrdinaryChart b (P.tame.geometricPoint X))
  (B : U'.OrdinaryChart c (Q.tame.geometricPoint Y))

/-- The normalized hyperspecial facet term with the chart's centralizer ratio. -/
def normalizedTerm (a : (U.family.data b).C) : ℂ :=
  (U.family.data b).facetTerm (U.family.measures b)
    (hyperspecialMass (Nat.card k) C.specialCount C.specialDim)
    (compactRatio A.characters A.hm.1) a

theorem normalizedTerm_eq (hs : U.Standard) (a : (U.family.data b).C) :
    A.normalizedTerm a = (compactRatio A.characters A.hm.1 : ℂ)⁻¹ *
      ((lieDiscriminantFactor F ((U.family.data b).point a) : ℂ) *
        ((U.count b a hs).toReal : ℂ)) := by
  rw [normalizedTerm, LieSumData.facetTerm_eq _ _
    (hyperspecialMass_pos Nat.card_pos C.specialCount_pos _), U.unitTerm_eq_count b a hs]

include A B in
theorem ratio_eq
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hx : HasToralLabel P.grading.graded X l) (hy : HasToralLabel Q.grading.graded Y l) :
    compactRatio A.characters A.hm.1 = compactRatio B.characters B.hm.1 := by
  let Z := A.labelled (conjugateToralChart S ρ π.proj C.P C.L.weight) hx
  let Z' := B.labelled (conjugateToralChart S ρ π'.proj C'.P C'.L.weight) hy
  have hp := hg.weyl_unit hr ρ
  exact Z.compactRatio_match Z' A.hm.1 B.hm.1 Z.reconstructs Z'.reconstructs hp
    (Z.equal_index Z' A.hm.1 B.hm.1 hp)

/-- No pairing of the double cosets is required. The ordinary labels select
which two counts to compare, but do not enter the cancellation. -/
theorem normalizedTerm_eq_iff
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hs : U.Standard) (hs' : U'.Standard)
    (hx : HasToralLabel P.grading.graded X l) (hy : HasToralLabel Q.grading.graded Y l)
    (a : (U.family.data b).C) (a' : (U'.family.data c).C) :
    A.normalizedTerm a = B.normalizedTerm a' ↔
      (U.count b a hs).toReal = (U'.count c a' hs').toReal := by
  have hreg := (P.tame.geometricPoint_regular X).mpr hx.1
  have hd := (map_ne_zero (algebraMap F (SeparableClosure F))).mp
    ((A.discriminant hreg a).trans_ne hreg.rootProduct_ne_zero)
  have hdpos : 0 < lieDiscriminantFactor F ((U.family.data b).point a) :=
    Real.sqrt_pos.2 ((LocalField.residueNormalizedAbsoluteValue F).pos hd)
  have hn : (lieDiscriminantFactor F ((U.family.data b).point a) : ℂ) ≠ 0 := by
    exact_mod_cast hdpos.ne'
  have hc : (compactRatio A.characters A.hm.1 : ℂ) ≠ 0 := by
    exact_mod_cast (compactRatio_pos A.characters A.hm.1).ne'
  rw [A.normalizedTerm_eq hs, B.normalizedTerm_eq hs', ← A.ratio_eq B hg hr hx hy,
    ← A.discriminantFactor_eq B hx hy a a', mul_right_inj' (inv_ne_zero hc),
    mul_right_inj' hn, Complex.ofReal_inj]

end Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart
