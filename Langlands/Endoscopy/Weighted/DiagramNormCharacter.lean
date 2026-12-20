import Langlands.Endoscopy.Weighted.RootNormCharacter
import Langlands.Endoscopy.Weighted.DiagramAdapted

/-! # Norm characters and adapted root data on a regular diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace DiagramRootChart
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S} {i : R.Index}

variable [CharZero F] {γ₀ : D'.X →+ Additive Kˣ} (hr : DiagramGroupRegular C γ₀)
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)

variable (R) in
/-- The norm characters on all symmetric representatives of a regular diagram. -/
def normCharacters : R.NormCharacters := by
  have h (i : R.Index) (hi : R.Symmetric i) :=
    RootCharacter.exists_normCharacter (spectral_root hK i) hi.reverses.involution
      hi.involutive (hi.involution_ne_one hr)
  exact ⟨fun i hi => (h i hi).choose, fun i hi => (h i hi).choose_spec.1,
    fun i hi => (h i hi).choose_spec.2⟩

omit [FiniteDimensional F K] [CharZero F] in
include hK in
theorem spectral_residue_lt : ‖(residueChar F : K)‖ < 1 := by
  rw [← map_natCast (algebraMap F K), hK, spectralNorm_extends]
  rw [← not_le, ← norm_one (α := F), localNormedField_le, map_one]
  exact (valuation_residueChar_lt_one F).not_ge

variable (R) [CharZero K] [IsUltrametricDist K] (ho : 2 < residueChar F)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp)

/-- Root data obtained by extending the quadratic characters tamely and using
one signed denominator for both group and Lie arguments. -/
def transferRoots : DiagramTransferRoots R :=
  let N := R.normCharacters hr hK
  N.adapted (N.extend (spectral_residue_lt hK) ho) s ε (R.signedDenominator hr hK)

theorem transferRoots_tame (i : R.Index) : TameRootCharacter ((R.transferRoots hr hK ho s ε).χ i) :=
  ((R.normCharacters hr hK).extend (spectral_residue_lt hK) ho i).tame

theorem transferRoots_denominator (i : R.Index) :
    (R.transferRoots hr hK ho s ε).denominator ε i = R.signedDenominator hr hK i :=
  (R.normCharacters hr hK).denominator_adapted _ _ _ _ i

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

theorem transferRoots_ramifiedData : (R.transferRoots hr hK ho s ε).RamifiedData ε :=
  (R.normCharacters hr hK).adapted_ramifiedData _ _ _ _ hK (spectral_residue_lt hK) ho
    (R.signedDenominator_sign hr hK)

theorem transferRoots_units (hperiod : ¬residueChar F ∣ T.n)
    (i : R.Index) (ht : ((R.transferRoots hr hK ho s ε).factor i).trivialOnUnits) :
    ‖((R.transferRoots hr hK ho s ε).a i : R.rootField i)‖ = 1 ∧
      ‖((R.transferRoots hr hK ho s ε).b i : R.rootField i)‖ = 1 :=
  (R.normCharacters hr hK).adapted_units _ _ _ _ hK (spectral_residue_lt hK) ho hperiod
    (R.signedDenominator_unit hr hK) i ht

theorem transferRoots_fourth {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)
    (hperiod : ¬residueChar F ∣ T.n) :
    (((R.transferRoots hr hK ho s ε).leading ε : ℂ) *
      typeThreeCorrection (R.transferRoots hr hK ho s ε).factor) ^ 4 = 1 := by
  rw [DiagramTransferRoots.leading_mul_correction _ ε hn hε (spectral_residue_lt hK) ho
    hperiod (R.transferRoots_units hr hK ho s ε hperiod)]
  exact DiagramTransferRoots.ramifiedProduct_fourth _ ε hn hε
    (R.transferRoots_ramifiedData hr hK ho s ε)

theorem transferRoots_leading {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)
    (hperiod : ¬residueChar F ∣ T.n) :
    ((R.transferRoots hr hK ho s ε).leading ε : ℂ) *
      typeThreeCorrection (R.transferRoots hr hK ho s ε).factor =
      ∏ i ∈ R.inertiaIndices, (R.transferRoots hr hK ho s ε).χ i
        (((R.orbit i).kind s).adaptedArgument (R.signedDenominator hr hK i) (R.value ε i)) :=
  (R.normCharacters hr hK).adapted_leading _ _ _ _ hK (spectral_residue_lt hK) ho hn hε
    hperiod (R.signedDenominator_unit hr hK)

end DiagramRootChart
end Langlands.Endoscopy.Weighted
