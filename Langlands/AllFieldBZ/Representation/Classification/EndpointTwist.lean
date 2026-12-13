import Langlands.AllFieldBZ.Representation.Classification.EndpointNecessary
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalTwistSupplement
import Langlands.AllField.LocalField.SmoothCharacterNormProofSupplement
import Langlands.Representation.Induction.NormalizedProductCharacterTwist
import Langlands.Representation.Category.Twist
import Langlands.Representation.Twist.SubquotientProof
import Langlands.JacquetLanglands.EssentiallySquareIntegrable

/-! # Common determinant twists and the unitary normalization

The induction comparison is adapted from `NormalizedProductCharacterTwist`.
The real power needed on the center follows from the smooth character norm
decomposition over a nonarchimedean local field. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint
open Langlands.GeneralLinear
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)
open Langlands.Classification (HasScalarCharacter)
open scoped NNReal

universe uF uV
section Comparison
variable {F : LocalFieldPackage.{uF}}
  (T : F.TopologicalData) {n : ℕ} (B : BlockShape n)
  (χ : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i))

private theorem blockTensor_determinant_twist :
    letI := T.topology
    B.blockTensor (fun i => twist (χ.toMonoidHom.comp determinant) (σ i)) =
      twist ((χ.toMonoidHom.comp determinant).comp (B.leviEmbedding F.Carrier))
        (B.blockTensor σ) := by
  let := T.topology
  let χL : Induction.SmoothCharacter ℂ (B.Levi F.Carrier) :=
    ⟨(χ.toMonoidHom.comp determinant).comp (B.leviEmbedding F.Carrier),
      χ.isOpen_ker.preimage ((T.generalLinearDeterminant n).continuous.comp
        (T.blockLeviEmbedding B).continuous)⟩
  have hcoord (i : Fin B.length) :
      (χL.coordinate i).toMonoidHom = χ.toMonoidHom.comp
        (determinant : GeneralLinear (B.size i) F.Carrier →* F.Carrierˣ) := by
    apply MonoidHom.ext
    intro g
    change χ.toMonoidHom (determinant (B.leviEmbedding F.Carrier (Pi.mulSingle i g))) =
      χ.toMonoidHom (determinant g)
    rw [Langlands.Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
    · simp
  simpa only [hcoord] using χL.external_coordinate_twist σ

/-- The two parabolic covariance actions agree after a common determinant twist. -/
theorem normalizedProductDeterminantTwistInducing_eq :
    letI := T.topology
    twist ((χ.toMonoidHom.comp determinant).comp (B.parabolic F.Carrier).subtype)
        (twist (T.parabolicHalfModulus B)
          ((B.blockTensor σ).comp (B.leviProjection F.Carrier))) =
      twist (T.parabolicHalfModulus B)
        ((B.blockTensor (fun i => twist (χ.toMonoidHom.comp determinant) (σ i))).comp
          (B.leviProjection F.Carrier)) := by
  let := T.topology
  rw [blockTensor_determinant_twist T B χ σ]
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change (χ.toMonoidHom (determinant g.val) : ℂ) •
      ((T.parabolicHalfModulus B g : ℂ) • B.blockTensor σ (B.leviProjection F.Carrier g) v) =
    (T.parabolicHalfModulus B g : ℂ) •
      ((χ.toMonoidHom (determinant
        (B.leviEmbedding F.Carrier (B.leviProjection F.Carrier g))) : ℂ) •
          B.blockTensor σ (B.leviProjection F.Carrier g) v)
  rw [determinant_blockParabolic, Langlands.Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding]
  exact smul_comm _ _ _

/-- Identity on tensor values, with the two actual covariance actions. -/
def normalizedProductDeterminantTwistInducingEquiv :
    letI := T.topology
    (twist ((χ.toMonoidHom.comp determinant).comp (B.parabolic F.Carrier).subtype)
      (twist (T.parabolicHalfModulus B)
        ((B.blockTensor σ).comp (B.leviProjection F.Carrier)))).Equiv
      (twist (T.parabolicHalfModulus B)
        ((B.blockTensor (fun i => twist (χ.toMonoidHom.comp determinant) (σ i))).comp
          (B.leviProjection F.Carrier))) := by
  letI := T.topology
  exact
    { toLinearEquiv := LinearEquiv.refl ℂ _
      isIntertwining' := fun g => by
        change (twist ((χ.toMonoidHom.comp determinant).comp (B.parabolic F.Carrier).subtype)
          (twist (T.parabolicHalfModulus B)
            ((B.blockTensor σ).comp (B.leviProjection F.Carrier)))) g = _
        rw [normalizedProductDeterminantTwistInducing_eq T B χ σ]
        rfl }

/-- Multiply an actual induced function by `χ(det g)`. No smoothness of the
block representations, admissibility, or irreducibility is required. -/
def normalizedProductDeterminantTwistEquiv :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    (twist (χ.toMonoidHom.comp determinant) (T.normalizedProductInduced B σ)).Equiv
      (T.normalizedProductInduced B
        (fun i => twist (χ.toMonoidHom.comp determinant) (σ i))) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  let χn : Induction.SmoothCharacter ℂ (GeneralLinear n F.Carrier) :=
    ⟨χ.toMonoidHom.comp determinant,
      χ.isOpen_ker.preimage (T.generalLinearDeterminant n).continuous⟩
  (Induction.smoothInductionTwistEquiv (B.parabolic F.Carrier) χn
    (twist (T.parabolicHalfModulus B)
      ((B.blockTensor σ).comp (B.leviProjection F.Carrier)))).trans
    (Induction.smoothInducedEquiv (B.parabolic F.Carrier)
      (normalizedProductDeterminantTwistInducingEquiv T B χ σ))

end Comparison

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData) {n : ℕ}
  {V : Type (max uF uV)} [AddCommGroup V] [Module ℂ V]

private theorem log_twisted (n : ℕ) (hn : 0 < n) (ω : F.Carrierˣ →* ℂˣ) (s : ℝ) :
    Real.log ‖((ω * (T.determinantPowerCharacter n s).comp GeneralLinear.scalar)
      (uniformizerUnit T) : ℂ)‖ / n = Real.log ‖(ω (uniformizerUnit T) : ℂ)‖ / n +
        s * Real.log (T.normalizedAbs (uniformizerUnit T : F.Carrier)) := by
  have hu := T.normalizedAbs_pos (uniformizerUnit T).ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.comp_apply,
    T.norm_determinantPowerCharacter_scalar, Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
      (Real.rpow_pos_of_pos hu _).ne', Real.log_rpow hu]
  field_simp

set_option maxHeartbeats 1000000 in
/-- Twisting every factor adds the same constant to the logarithmic endpoints. -/
theorem condition_of_twist (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (s : ℝ)
    (h : Condition T (realPowerTwist (T.determinantNorm n) s ρ)) : Condition T ρ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  intro B σ ω hi hω he i j hi0 hj hij
  let χ : Induction.SmoothCharacter ℂ F.Carrierˣ :=
    ⟨realPowerCharacter T.normalizedAbsUnits s,
      isOpen_ker_realPowerCharacter _ T.isOpen_ker_normalizedAbsUnits s⟩
  let σ' := fun i => (σ i).twist (T.determinantPowerCharacter (B.size i) s)
    (T.isOpen_ker_determinantPowerCharacter (B.size i) s)
  let ω' := fun i => ω i * (T.determinantPowerCharacter (B.size i) s).comp GeneralLinear.scalar
  have hi' : ∀ i, (σ' i).IsIrreducible := fun i => (isIrreducible_twist_iff _ _).mpr (hi i)
  have hω' : ∀ i, HasScalarCharacter (σ' i).representation GeneralLinear.scalar (ω' i) := by
    intro i a v
    change (T.determinantPowerCharacter (B.size i) s (GeneralLinear.scalar a) : ℂ) •
      (σ i).representation (GeneralLinear.scalar a) v = _
    rw [hω i, smul_smul, mul_comm]
    rfl
  obtain ⟨hρ, f, hf⟩ := he
  let e := normalizedProductDeterminantTwistEquiv T B χ (fun i => (σ i).representation)
  let f' := twistIntertwining (T.determinantPowerCharacter n s) f
  have ho := h B σ' ω' hi' hω' ⟨(isIrreducible_twist_iff _ _).mpr hρ,
    e.toIntertwiningMap.comp f', e.injective.comp hf⟩ i j hi0 hj hij
  unfold ω' at ho
  rw [log_twisted T _ (B.positive i), log_twisted T _ (B.positive j), add_lt_add_iff_right] at ho
  exact ho

theorem condition_twist (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (s : ℝ)
    (h : Condition T ρ) : Condition T (realPowerTwist (T.determinantNorm n) s ρ) := by
  apply condition_of_twist T _ (-s)
  rwa [realPowerTwist_neg_cancel]

/-- Match the determinant norm in the analytic definition to the package norm. -/
theorem determinant_norm_eq (n : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    JacquetLanglands.determinantNorm F.Carrier n = T.determinantNorm n := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply NNReal.eq
  exact T.residueNormalizedAbsoluteValue_eq_normalizedAbs _

/-- An irreducible admissible representation acquires unitary central character
by twisting by the negative of its central real exponent. -/
theorem unitary_twist (hn : 0 < n) (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (hi : ρ.IsIrreducible) :
    letI := T.topology
    IsAdmissible ρ → ∃ s : ℝ, Nonempty (UnitaryCentralCharacter
      (realPowerTwist (T.determinantNorm n) (-s) ρ)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  intro ha
  obtain ⟨χ, ⟨hlc, hact⟩, _⟩ := admissibleSchur_centralCharacter ρ ha hi
  let ω := χ.comp GeneralLinear.scalarToCenter
  have hω : IsOpen (ω.ker : Set F.Carrierˣ) := by
    have hc : Continuous (GeneralLinear.scalarToCenter (R := F.Carrier) (n := n)) :=
      GeneralLinear.scalarContinuous.continuous.subtype_mk _
    exact (hlc.comp_continuous hc).isOpen_fiber 1
  obtain ⟨r, hr, _⟩ := LocalFieldData.smoothCharacterNormDecomposition F.Carrier T ω hω
  let s := r / (n : ℝ)
  let ψ := (T.determinantPowerCharacter n (-s)).comp (Subgroup.center (GeneralLinear n F.Carrier)).subtype
  refine ⟨s, ⟨{ character := ψ * χ, isOpen_ker := ?_, norm_eq_one := ?_, acts := ?_ }⟩⟩
  · have hψ : IsOpen (ψ.ker : Set (Subgroup.center (GeneralLinear n F.Carrier))) :=
      (T.isOpen_ker_determinantPowerCharacter n (-s)).preimage continuous_subtype_val
    have hχ : IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F.Carrier))) := hlc.isOpen_fiber 1
    refine Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ χ.ker) ?_ (hψ.inter hχ)
    intro z hz
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, (MonoidHom.mem_ker).1 hz.1,
      (MonoidHom.mem_ker).1 hz.2, mul_one]
  · intro z
    have hz : z.val ∈ (GeneralLinear.scalar (n := n) (R := F.Carrier)).range := by
      rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact z.property
    obtain ⟨a, ha⟩ := hz
    have hza : z = GeneralLinear.scalarToCenter a := Subtype.ext ha.symm
    rw [hza, MonoidHom.mul_apply, Units.val_mul, norm_mul]
    change ‖(T.determinantPowerCharacter n (-s) (GeneralLinear.scalar a) : ℂ)‖ * ‖(ω a : ℂ)‖ = 1
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [T.norm_determinantPowerCharacter_scalar, hr, ← Real.rpow_add (T.normalizedAbs_pos a.ne_zero),
      show (n : ℝ) * -s + r = 0 by unfold s; field_simp; ring, Real.rpow_zero]
  · intro z v
    change (ψ z : ℂ) • ρ z v = _
    rw [hact, smul_smul, MonoidHom.mul_apply, Units.val_mul]

end Langlands.AllFieldBZ.Endpoint
