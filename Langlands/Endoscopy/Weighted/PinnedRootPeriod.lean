import Langlands.Endoscopy.Weighted.PinnedSignedRoots
import Langlands.Endoscopy.Weighted.LocalExponential.LatticePeriod

/-! # Periods and units for signed root data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie RationalLie Nonstandard CharZeroLocalField LocalGalois LocalGalois.Separable
open Langlands.LinearAlgebra.RootDatumEllipticDescent
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Period
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

/-- The least period on the ambient cocharacters, independently of the
    exponent chosen to present the diagram quotient. -/
def DiagramTorusMaps.latticePeriod (T : DiagramTorusMaps D D' E A B) : ℕ :=
  orderOf (diagramTwist (D := D) T.θ).toLinearMap

theorem DiagramTorusMaps.coprime_latticePeriod (T : DiagramTorusMaps D D' E A B) {d : ℕ}
    (hb : WaldspurgerBound F (Module.finrank ℤ D.Y) d) :
    (residueChar F).Coprime T.latticePeriod := by
  have hp : (residueChar F).Prime := Fact.out
  apply LocalExp.coprime_orderOf_lattice
  · by_contra! h
    obtain ⟨e, he, _, _, hψ⟩ := hb
    have := hψ _ hp.pos h
    have := Nat.le_mul_of_pos_right (residueChar F) he
    omega
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨T.n, T.quotient.positive, ?_⟩
    ext x
    rw [Module.End.pow_apply]
    change (diagramTwist (D := D) T.θ)^[T.n] x = x
    rw [← LinearEquiv.pow_apply, T.quotient.period]
    rfl

theorem DiagramRootOrbit.length_dvd_latticePeriod (o : DiagramRootOrbit C) :
    o.length ∣ T.latticePeriod := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  apply D.datum.coroot.injective
  have h (l : ℕ) : D.datum.coroot (T.θ.indexEquiv^[l] o.α) =
      ((diagramTwist (D := D) T.θ).toLinearMap ^ l) (D.datum.coroot o.α) := by
    rw [Module.End.pow_apply]
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coroot_indexEquiv, ih]
      rfl
  rw [h, DiagramTorusMaps.latticePeriod, pow_orderOf_eq_one]
  rfl

theorem DiagramRootOrbit.scale_norm_of_bound (o : DiagramRootOrbit C)
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] (z : K)
    (hp : ‖(residueChar F : K)‖ < 1) {d : ℕ}
    (hb : WaldspurgerBound F (Module.finrank ℤ D.Y) d) : ‖(o.scaleUnit z : K)‖ = 1 := by
  have hc := (T.coprime_latticePeriod hb).of_dvd_right
    ((o.scale_dvd z).trans o.length_dvd_latticePeriod)
  have hprime : (residueChar F).Prime := Fact.out
  exact norm_natCast_eq_one_of_not_dvd hp (hprime.coprime_iff_not_dvd.mp hc)

end Period

namespace PinnedLieTarget

variable [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable (hK : ∀ z : D.L, ‖z‖ = spectralNorm F D.L z) (ho : 2 < residueChar F)
  (r : DiagramTorusMatch D.R) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : r.ε ^ n = 1)
  (hs : IsSplitTorus (baseChanged F (inertiaFixedField F) D.S.toGrp))

include hs in
/-- The signed denominator absorbs the orbit multiplier in the leading
    term, so no choice of period enters the computation of this term. -/
theorem signed_constants :
    let R := (D.signed hK ho).source ho r hn hε
    (∀ i, (R.q.factor i).trivialOnUnits) ∧
    (∀ i, ‖(R.q.a i : R.R.rootField i)‖ = 1) ∧
    R.q.leading R.m.ε = 1 ∧ typeThreeCorrection R.q.factor = 1 := by
  let q := D.R.transferRoots D.m.regular hK ho D.q.s r.ε
  have hu := D.R.no_reversal_of_unramified D.m.regular hs D.m.split
  have hd := fun i => D.R.signedDenominator_unit D.m.regular hK i (hu i)
  have hχ (i) : (q.factor i).trivialOnUnits :=
    ((D.R.normCharacters D.m.regular hK).trivialOnUnits_iff hK
      (DiagramRootChart.spectral_residue_lt hK) ho _ _ _ _ i).mpr (hu i)
  have hp (i) : ‖(residueChar F : D.R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : D.R.rootField i)‖ = ‖(residueChar F : D.L)‖ :=
      congrArg (fun z : D.L => ‖z‖) (map_natCast (D.R.rootField i).val (residueChar F))
    exact he.trans_lt (DiagramRootChart.spectral_residue_lt hK)
  let : ∀ i, IsUltrametricDist (D.R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have h2 (i) : ‖(2 : D.R.rootField i)‖ = 1 := by
    simpa using norm_natCast_eq_one_of_not_dvd (hp i) (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have ha (i) : ‖(q.a i : D.R.rootField i)‖ = 1 :=
    RestrictedRootCase.adjusted_unit _ _ (h2 i) (hd i)
  refine ⟨hχ, ha, ?_, ?_⟩
  · change q.leading r.ε = 1
    apply rootConstant_eq_one q.factor _ _ hχ hp ho _ ha
    · intro i
      rw [show q.denominator r.ε i = _ from
        D.R.transferRoots_denominator D.m.regular hK ho D.q.s r.ε i]
      exact hd i
    · exact fun i => primeToRoot_rootFieldValue D.L D.S (D.R.character i) hn hε
  · change typeThreeCorrection q.factor = 1
    apply Finset.prod_eq_one
    intro i _
    unfold RootFactor.correction
    split
    · exact hχ i _ (h2 i)
    · rfl

include hs in
theorem signed_units_of_bound {d : ℕ} (hb : WaldspurgerBound F (Module.finrank ℤ D.D.Y) d) :
    let R := (D.signed hK ho).source ho r hn hε
    R.q.UnitData := by
  obtain ⟨hχ, ha, _⟩ := D.signed_constants hK ho r hn hε hs
  refine ⟨hχ, ha, ?_⟩
  intro i
  have hp : ‖(residueChar F : D.R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : D.R.rootField i)‖ = ‖(residueChar F : D.L)‖ :=
      congrArg (fun z : D.L => ‖z‖) (map_natCast (D.R.rootField i).val (residueChar F))
    exact he.trans_lt (DiagramRootChart.spectral_residue_lt hK)
  let : IsUltrametricDist (D.R.rootField i) := IsUltrametricDist.subtype _
  have hu := D.R.no_reversal_of_unramified D.m.regular hs D.m.split
  have hd := D.R.signedDenominator_unit D.m.regular hK i (hu i)
  change ‖(↑(((D.R.orbit i).scaleUnit (D.R.value r.ε i))⁻¹ *
    D.R.signedDenominator D.m.regular hK i) : D.R.rootField i)‖ = 1
  rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    (D.R.orbit i).scale_norm_of_bound _ hp hb, hd, inv_one, one_mul]

include hs in
theorem signed_corrected_of_split :
    let R := (D.signed hK ho).source ho r hn hε
    correctedDeltaII R.q.factor (R.R.value (R.m.ε * R.m.g)) =
      R.q.lieProduct R.m.ε R.m.X := by
  let R := (D.signed hK ho).source ho r hn hε
  have he := R.q.corrected_eq R.m.ε R.m.hexp R.m.continuous R.m.split R.m.bound
    R.odd R.order R.torsion R.m.nilpotent R.m.exponential R.tame
  have hl : R.q.leading R.m.ε = 1 := (D.signed_constants hK ho r hn hε hs).2.2.1
  rw [hl, Units.val_one, one_mul] at he
  exact he

end PinnedLieTarget
end Langlands.Endoscopy.Weighted
