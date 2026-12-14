import Langlands.Shimura.Unitary.HarrisClozelCompactSelector
import Langlands.Shimura.Unitary.HarrisClozelDivisionExceptionalTests
import Langlands.JacquetLanglands.DivisionCutoffCoefficient
import Langlands.JacquetLanglands.TwistCompatibility
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Topology.ComplexCharacterExtension

/-! # A test selecting division representations with a supercuspidal partner -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.HarrisClozel

open MeasureTheory HarmonicAnalysis Hecke JacquetLanglands Plancherel
open BinaryElementary.Reduced CentralSimple
open scoped TensorProduct

private theorem factor_character {G B : Type} [Group G] [CommGroup B] (q : G →* B)
    (χ : G →* ℂˣ) (hχ : q.ker ≤ χ.ker) : ∃ η : B →* ℂˣ, η.comp q = χ := by
  let r := QuotientGroup.quotientKerEquivRange q
  let δ := (QuotientGroup.lift q.ker χ hχ).comp r.symm.toMonoidHom
  obtain ⟨η, he⟩ := Topology.exists_complex_character_extension q.range.subtype
    Subtype.val_injective δ
  refine ⟨η, MonoidHom.ext fun g => ?_⟩
  have h := DFunLike.congr_fun he (r (QuotientGroup.mk g))
  change η (q g) = QuotientGroup.lift q.ker χ hχ (r.symm (r (QuotientGroup.mk g))) at h
  rw [r.symm_apply_apply] at h
  exact h

variable (F D : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D]

private theorem orderKernel_open : IsOpen ((divisionNormOrder F D).ker : Set Dˣ) :=
  (divisionNormOrder_isLocallyConstant F D).isOpen_fiber 1

private theorem orderKernel_compact : IsCompact ((divisionNormOrder F D).ker : Set Dˣ) := by
  have h : ((divisionNormOrder F D).ker : Set Dˣ) = DivisionCutoff.ord F D ⁻¹' {0} := by
    ext x
    change divisionNormOrder F D x = 1 ↔ (divisionNormOrder F D x).toAdd = 0
    rfl
  rw [h]
  exact DivisionCutoff.isCompact_ord_preimage F D _ (Set.finite_singleton _)

variable [Algebra.IsCentral F D]

omit [TopologicalSpace D] [IsModuleTopology F D] in
/-- A character trivial on the order-zero units factors through reduced norm
by a character trivial on the local field units of order zero. -/
theorem exists_unramified_reducedNorm_character (χ : Dˣ →* ℂˣ)
    (hχ : (divisionNormOrder F D).ker ≤ χ.ker) :
    ∃ η : Fˣ →* ℂˣ, IsOpen (η.ker : Set Fˣ) ∧ (fieldOrderUnits F).ker ≤ η.ker ∧
      η.comp (coefficientNorm F D) = χ := by
  obtain ⟨ξ, rfl⟩ := factor_character (divisionNormOrder F D) χ hχ
  let η := (ξ.comp (fieldOrderUnits F)) ^ reducedDegree F D
  have hc : IsLocallyConstant η := (fieldOrderUnits_isLocallyConstant F).comp
    (fun z => ξ z ^ reducedDegree F D)
  refine ⟨η, hc.isOpen_fiber 1, fun a ha => ?_, MonoidHom.ext fun g => ?_⟩
  · change ξ (fieldOrderUnits F a) ^ reducedDegree F D = 1
    rw [show fieldOrderUnits F a = 1 from ha, map_one, one_pow]
  · have hn : Units.map (Algebra.norm F : D →* F) g = coefficientNorm F D g ^ reducedDegree F D := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact CentralDivision.regularNorm_eq_reducedNorm_pow F D g.val
    change ξ (fieldOrderUnits F (coefficientNorm F D g)) ^ reducedDegree F D =
      ξ (fieldOrderUnits F (Units.map (Algebra.norm F : D →* F) g))
    rw [hn, map_pow, map_pow]

variable [CharZero F] [IsTopologicalGroup Dˣ] [T2Space Dˣ] [LocallyCompactSpace Dˣ]
  [TotallyDisconnectedSpace Dˣ]

private local instance : MeasurableSpace Dˣ := borel _
private local instance : BorelSpace Dˣ := ⟨rfl⟩

variable (μ : Measure Dˣ) [μ.IsHaarMeasure]
  {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ Dˣ V) (hτ : IsAdmissible τ)
  (ht : τ.IsIrreducible)

/-- Inverse character of the division representation cut off at order zero. -/
def divisionSelector (hτ : IsAdmissible τ) (ht : τ.IsIrreducible) : SchwartzBruhat Dˣ :=
  letI := irreducibleDivisionUnitsFiniteDimensional F D τ hτ.1 ht
  compactSelector (divisionNormOrder F D).ker τ (orderKernel_open F D)
    (orderKernel_compact F D) hτ

omit [CharZero F] in
theorem divisionSelector_distribution_ne_zero :
    Character.distribution μ τ hτ (divisionSelector F D τ hτ ht) ≠ 0 := by
  let _ := irreducibleDivisionUnitsFiniteDimensional F D τ hτ.1 ht
  exact compactSelector_distribution_ne_zero μ _ _ _ τ hτ ht

/-- Nonzero operator action on another irreducible admissible division
representation gives a supercuspidal Jacquet–Langlands partner. -/
theorem divisionSelector_supercuspidal [μ.IsMulRightInvariant] {n : ℕ}
    (π : Representation ℂ (GeneralLinear n F) X)
    (hp : GeneralLinear.IsSupercuspidal π) (hj : IsJacquetLanglandsPair F D n π τ)
    (ρ : Representation ℂ Dˣ W) (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hne : integratedAction μ ρ hρ.1 (divisionSelector F D τ hτ ht) ≠ 0) :
    ∃ σ : Representation ℂ (GeneralLinear n F) X,
      GeneralLinear.IsSupercuspidal σ ∧ IsJacquetLanglandsPair F D n σ ρ := by
  let _ := irreducibleDivisionUnitsFiniteDimensional F D τ hτ.1 ht
  let _ := irreducibleDivisionUnitsFiniteDimensional F D ρ hρ.1 hi
  have hcomm (x y : Dˣ) : x * y * x⁻¹ * y⁻¹ ∈ (divisionNormOrder F D).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨χ, hχ, ⟨e⟩⟩ := exists_twist_of_compactSelector μ (divisionNormOrder F D).ker
    (orderKernel_open F D) (orderKernel_compact F D) τ hτ ρ hρ hcomm ht hi hne
  obtain ⟨η, he, -, rfl⟩ := exists_unramified_reducedNorm_character F D χ hχ
  refine ⟨twist (η.comp GeneralLinear.determinant) π, ?_,
    (hj.twist η he).of_equiv (Representation.Equiv.refl _) e.symm⟩
  apply (GeneralLinear.isSupercuspidal_twist_iff (η.comp (GeneralLinear.determinant (n := n)))
    (he.preimage Matrix.GeneralLinearGroup.continuous_det) ?_ π).mpr hp
  intro g hg
  change η (GeneralLinear.determinant g) = 1
  rw [show GeneralLinear.determinant g = 1 from hg, map_one]

end Langlands.Shimura.HarrisClozel
