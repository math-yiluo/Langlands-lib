import Langlands.Endoscopy.Weighted.DiagramGeometricProduct
import Langlands.Endoscopy.Weighted.PinnedRootPeriod
import Langlands.Endoscopy.Weighted.DiagramBarredReflection

/-! # Signed denominators and the contribution of inertia for geometric shifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramRootChart
open GroupScheme GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

variable {D M E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D M E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

section Auxiliary
variable (K : Type) [Field K] [CharZero K]

private theorem two_pow (n : ℤ) (hn : n ≠ 0) : (2 : K) ^ n ≠ 1 ∧ (2 : K) ^ n ≠ -1 := by
  have h : (2 : ℚ) ^ n ≠ 1 := by
    intro he
    exact hn (zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
      (he.trans (zpow_zero _).symm))
  have hm : (2 : ℚ) ^ n ≠ -1 := ne_of_gt (lt_trans (by norm_num : (-1 : ℚ) < 0)
    (zpow_pos (by norm_num) _))
  constructor
  · simpa using ((Rat.castHom K).injective.ne h)
  · simpa using ((Rat.castHom K).injective.ne hm)

/-- A regular evaluation for constructing the involutions over the splitting
field. It need not be the image of a rational point of the frame torus. -/
theorem exists_regular (C : DiagramAmbient P H G) (hb : T.θ.indexEquiv '' D.simple = D.simple) :
    ∃ γ₀ : M.X →+ Additive Kˣ, DiagramGroupRegular C γ₀ := by
  obtain ⟨y, hy⟩ := C.regular_fixed hb
  let u := Units.mk0 (2 : K) (by norm_num)
  let f := fun χ => M.datum.toLinearMap χ (T.π (C.g y))
  let γ₀ : M.X →+ Additive Kˣ := AddMonoidHom.mk' (fun χ => Additive.ofMul (u ^ f χ)) (by
    intro χ ψ
    simp only [f, map_add, LinearMap.add_apply, zpow_add, ofMul_mul])
  refine ⟨γ₀, fun α χ hn => ?_⟩
  have h0 : f χ ≠ 0 := by
    have hp := Function.minimalPeriod_pos_of_mem_periodicPts
      (T.θ.indexEquiv.injective.mem_periodicPts α)
    unfold f
    rw [hn.on_fixed C]
    exact mul_ne_zero (by exact_mod_cast hp.ne') (hy α)
  change (↑(u ^ f χ) : K) ≠ _
  rw [Units.val_zpow_eq_zpow_val]
  unfold diagramRootSign
  split
  · exact (two_pow K _ h0).2
  · exact (two_pow K _ h0).1

end Auxiliary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {K : Type} [NormedField K] [CharZero K] [Algebra F K] [FiniteDimensional F K]
  [IsUltrametricDist K] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : DiagramRootChart C K S} {g : rationalPoints S.toGrp}
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace RootShift
variable (v : R.RootShift g) {γ₀ : M.X →+ Additive Kˣ} (hr : DiagramGroupRegular C γ₀)
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z) (ho : 2 < residueChar F)
  (s : D.Y →+ Additive ℂˣ)

/-- Both denominators are derived from the same signed element of the root field. -/
def signed : DiagramTransferRoots R :=
  let N := R.normCharacters hr hK
  let d := R.signedDenominator hr hK
  N.roots (N.extend (spectral_residue_lt hK) ho) s
    (fun i => ((R.orbit i).kind s).adjusted (d i))
    (fun i => ((R.orbit i).scaleUnit (v.torsion i))⁻¹ * d i)

theorem denominator_signed (i : R.Index) :
    v.denominator (v.signed hr hK ho s) i = R.signedDenominator hr hK i :=
  mul_inv_cancel_left _ _

omit [CharZero K] in
theorem tame (i : R.Index) : TameRootCharacter ((v.signed hr hK ho s).χ i) :=
  ((R.normCharacters hr hK).extend (spectral_residue_lt hK) ho i).tame

omit [CharZero K] in
theorem asymmetric (i : R.Index) (hi : ¬R.Symmetric i) (z : R.rootField i) (hz : z ≠ 0) :
    (v.signed hr hK ho s).χ i z = 1 :=
  (R.normCharacters hr hK).asymmetric
    ((R.normCharacters hr hK).extend (spectral_residue_lt hK) ho) s _ _ i hi z hz

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

omit [CharZero K] in
theorem ramified : ramifiedRootIndices (v.signed hr hK ho s).factor = R.inertiaIndices :=
  (R.normCharacters hr hK).ramified_eq hK (spectral_residue_lt hK) ho _ _ _ _

omit [CharZero K] in
theorem units_iff (i : R.Index) :
    ((v.signed hr hK ho s).factor i).trivialOnUnits ↔ ¬R.InertiaSymmetric i :=
  (R.normCharacters hr hK).trivialOnUnits_iff hK (spectral_residue_lt hK) ho _ _ _ _ i

omit [CharZero F] [CharZero K] [FiniteDimensional F K] [IsUltrametricDist K] [Normal F K]
  [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)] in
include hK in
private theorem small (i : R.Index) : ‖(residueChar F : R.rootField i)‖ < 1 := by
  have he : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
    congrArg norm (map_natCast (R.rootField i).val _)
  exact he.trans_lt (spectral_residue_lt hK)

theorem units (i : R.Index) (hi : ¬R.InertiaSymmetric i) :
    ‖((v.signed hr hK ho s).a i : R.rootField i)‖ = 1 ∧
      ‖(v.denominator (v.signed hr hK ho s) i : R.rootField i)‖ = 1 := by
  have hd := R.signedDenominator_unit hr hK i hi
  let : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
  rw [v.denominator_signed]
  refine ⟨RestrictedRootCase.adjusted_unit _ _ ?_ hd, hd⟩
  simpa using norm_natCast_eq_one_of_not_dvd (small hK i) (Nat.not_dvd_of_pos_of_lt (by decide) ho)

/-- Only inertia reversals contribute to the leading term with its type three correction. -/
theorem residual :
    let q := v.signed hr hK ho s
    (v.leading q : ℂ) * typeThreeCorrection q.factor =
      ∏ i ∈ R.inertiaIndices, q.χ i ((q.factor i).residualArgument (v.torsion i)
        (R.signedDenominator hr hK i)) := by
  let q := v.signed hr hK ho s
  let : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have hu := fun i ht => v.units hr hK ho s i ((v.units_iff hr hK ho s i).mp ht)
  dsimp only [leading]
  rw [rootConstant_ramified q.factor v.torsion (v.denominator q) (small hK) ho v.prime hu,
    v.ramified]
  exact Finset.prod_congr rfl fun i _ => by rw [v.denominator_signed]; rfl

variable (hu : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
  (hs : IsSplitTorus (baseChanged F K S.toGrp))
include hu hs

theorem unramified :
    let q := v.signed hr hK ho s
    v.leading q = 1 ∧ typeThreeCorrection q.factor = 1 := by
  let q := v.signed hr hK ho s
  let : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have hn := R.no_reversal_of_unramified hr hu hs
  have hc (i) : (q.factor i).trivialOnUnits := (v.units_iff hr hK ho s i).mpr (hn i)
  have hd (i) := v.units hr hK ho s i (hn i)
  constructor
  · exact rootConstant_eq_one q.factor _ _ hc (small hK) ho v.prime
      (fun i => (hd i).1) (fun i => (hd i).2)
  · apply Finset.prod_eq_one
    intro i _
    unfold RootFactor.correction
    split
    · apply hc i
      simpa using norm_natCast_eq_one_of_not_dvd (small hK i) (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    · rfl

theorem unitData {d : ℕ} (hb : WaldspurgerBound F (Module.finrank ℤ D.Y) d) :
    (v.signed hr hK ho s).UnitData := by
  have hn := R.no_reversal_of_unramified hr hu hs
  refine ⟨fun i => (v.units_iff hr hK ho s i).mpr (hn i),
    fun i => (v.units hr hK ho s i (hn i)).1, ?_⟩
  intro i
  let : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
  change ‖(↑(((R.orbit i).scaleUnit (v.torsion i))⁻¹ *
    R.signedDenominator hr hK i) : R.rootField i)‖ = 1
  rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    (R.orbit i).scale_norm_of_bound _ (small hK i) hb, R.signedDenominator_unit hr hK i (hn i),
    inv_one, one_mul]

end RootShift
end Langlands.Endoscopy.Weighted.DiagramRootChart
