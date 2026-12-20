import Langlands.Endoscopy.Weighted.DiagramDenominator

/-! # Adapted group and Lie denominators -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

namespace RestrictedRootCase
variable {L : Type*} [NormedField L] [CharZero L] (k : RestrictedRootCase) (d : Lˣ)

/-- Absorb the factor of two from differentiating the square. -/
def adjusted : Lˣ := if k = .squared then Units.mk0 2 (by norm_num) * d else d

theorem adjusted_sign (τ : L ≃+* L) (h : τ d = -(d : L)) :
    τ (k.adjusted d) = -(k.adjusted d : L) := by
  unfold adjusted
  split
  · rw [Units.val_mul, Units.val_mk0, map_mul, map_ofNat, h, mul_neg]
  · exact h

theorem adjusted_unit (h2 : ‖(2 : L)‖ = 1) (h : ‖(d : L)‖ = 1) :
    ‖(k.adjusted d : L)‖ = 1 := by
  unfold adjusted
  split
  · rw [Units.val_mul, Units.val_mk0, norm_mul, h2, h, one_mul]
  · exact h

open scoped Classical in
/-- The arguments remaining at the two possible signs of the semisimple norm. -/
def adaptedArgument (z : L) : L :=
  match k with
  | .ordinary => if z = -1 then -2 / d.val else 1
  | .doubled => if z = -1 then -d.val else 2
  | _ => 1

theorem residual_adjusted (χ : L →*₀ ℂ) (z : L) (hz : z = 1 ∨ z = -1) :
    (RootFactor.mk k (k.adjusted d) χ).residualArgument z d = k.adaptedArgument d z := by
  have hne : (1 : L) ≠ -1 := by norm_num
  rcases hz with rfl | rfl
  · rw [RootFactor.residual_at_one]
    cases k <;> simp [adjusted, adaptedArgument, hne, d.ne_zero]
  · rw [RootFactor.residual_at_neg_one]
    cases k <;> simp [adjusted, adaptedArgument, d.ne_zero]

end RestrictedRootCase

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace DiagramRootChart
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S} {i : R.Index}

namespace NormCharacters
variable [CharZero K] (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp) (d : ∀ i, (R.rootField i)ˣ)

/-- Group and Lie data obtained from a common signed denominator. -/
def adapted : DiagramTransferRoots R :=
  N.roots e s (fun i => ((R.orbit i).kind s).adjusted (d i))
    (fun i => ((R.orbit i).scaleUnit (R.value ε i))⁻¹ * d i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] in
theorem denominator_adapted (i : R.Index) : (N.adapted e s ε d).denominator ε i = d i :=
  mul_inv_cancel_left _ _

variable [CharZero F] [IsUltrametricDist K]
  [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)
  (hp : ‖(residueChar F : K)‖ < 1) (ho : 2 < residueChar F)

include hK hp ho in
theorem adapted_ramifiedData (hs : ∀ i (h : R.Symmetric i), h.signAut (d i) = -(d i : R.rootField i)) :
    (N.adapted e s ε d).RamifiedData ε := by
  apply N.ramifiedData_of_signs hK hp ho
  · intro i h
    exact RestrictedRootCase.adjusted_sign _ _ _ (hs i h)
  intro i h _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, DiagramRootOrbit.scaleUnit, Units.val_mk0,
    map_mul, map_inv₀, map_natCast, hs i h, mul_neg]

include hK hp ho in
theorem adapted_units (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i, ¬R.InertiaSymmetric i → ‖(d i : R.rootField i)‖ = 1)
    (i : R.Index) (ht : ((N.adapted e s ε d).factor i).trivialOnUnits) :
    ‖((N.adapted e s ε d).a i : R.rootField i)‖ = 1 ∧
      ‖((N.adapted e s ε d).b i : R.rootField i)‖ = 1 := by
  have hd := hu i ((N.trivialOnUnits_iff hK hp ho e s _ _ i).mp ht)
  let : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
  have hp' : ‖(residueChar F : R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
      congrArg norm (map_natCast (R.rootField i).val _)
    exact he.trans_lt hp
  refine ⟨RestrictedRootCase.adjusted_unit _ _ ?_ hd, ?_⟩
  · simpa using norm_natCast_eq_one_of_not_dvd hp' (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  · simp only [adapted, roots, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      (R.orbit i).scale_norm _ hp' hperiod, hd, inv_one, one_mul]

variable {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)

include hK hp ho hn hε in
theorem adapted_leading (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i, ¬R.InertiaSymmetric i → ‖(d i : R.rootField i)‖ = 1) :
    ((N.adapted e s ε d).leading ε : ℂ) * typeThreeCorrection (N.adapted e s ε d).factor =
      ∏ i ∈ R.inertiaIndices, (N.adapted e s ε d).χ i
        (((R.orbit i).kind s).adaptedArgument (d i) (R.value ε i)) := by
  classical
  rw [DiagramTransferRoots.leading_mul_correction _ ε hn hε hp ho hperiod
    (N.adapted_units e s ε d hK hp ho hperiod hu), DiagramTransferRoots.ramifiedProduct]
  have hset : ramifiedRootIndices (N.adapted e s ε d).factor = R.inertiaIndices :=
    N.ramified_eq hK hp ho e s _ _
  rw [hset]
  apply Finset.prod_congr rfl
  intro i hi
  have hs : R.InertiaSymmetric i := (Finset.mem_filter.mp hi).2
  rw [N.denominator_adapted]
  exact congrArg ((N.adapted e s ε d).χ i) (RestrictedRootCase.residual_adjusted _ _ _ _
    (hs.sign hn hε))

end NormCharacters
end DiagramRootChart
end Langlands.Endoscopy.Weighted
