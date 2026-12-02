import Langlands.JacquetLanglands.TransferInputs.CentralCharacterNormalization
import Langlands.Representation.LevelZero.Existence
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.Smooth.Schur.Proof

/-! # Auxiliary supercuspidals with finite-order scalar character -/

noncomputable section

namespace Langlands.JacquetLanglands

universe u

open GeneralLinear

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1600000 in
/-- In positive rank there is an irreducible supercuspidal representation whose
scalar character is continuous and has finite order. -/
theorem exists_finiteOrder_supercuspidal {n : ℕ} (hn : 0 < n) :
    ∃ (τ : SmoothRep.{0, u, u} ℂ (GeneralLinear n F)) (η : Fˣ →ₜ* ℂˣ) (m : ℕ),
      τ.representation.IsIrreducible ∧ IsSupercuspidal τ.representation ∧
      0 < m ∧ η ^ m = 1 ∧
      ∀ a : Fˣ, τ.representation (GeneralLinear.scalar a) = (η a : ℂ) • 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨ρ, hρ, hadm, hJac⟩ := LevelZero.exists_irreducible_supercuspidal_smoothRep F k
  have hsup : IsSupercuspidal ρ.representation := ⟨hadm, hJac⟩
  obtain ⟨ψ, ⟨hψ, hψZ⟩, -⟩ := admissibleSchur_centralCharacter ρ.representation hadm hρ
  let scalarZ := GeneralLinear.scalarToCenter (R := F) (n := k + 1)
  have hscalarZ : Continuous scalarZ :=
    (GeneralLinear.scalarContinuous (R := F) (n := k + 1)).continuous.subtype_mk _
  let ω : Fˣ →* ℂˣ := ψ.comp scalarZ
  have hω : IsOpen (ω.ker : Set Fˣ) :=
    (hψ.comp_continuous hscalarZ).isOpen_fiber (1 : ℂˣ)
  obtain ⟨χ, hχ, -, hnew, ⟨m, hm, hpow⟩, -⟩ :=
    exists_unramified_normalization_to_finite_order ω hω hn
  let χdet := χ.comp (GeneralLinear.determinant (R := F) (n := k + 1))
  have hχdet : IsOpen (χdet.ker : Set (GeneralLinear (k + 1) F)) :=
    hχ.preimage GeneralLinear.determinantContinuous.continuous
  have hdetKer : (GeneralLinear.determinant (R := F) (n := k + 1)).ker ≤ χdet.ker := by
    intro g hg
    change χ (GeneralLinear.determinant g) = 1
    rw [MonoidHom.mem_ker.mp hg, map_one]
  let τ := ρ.twist χdet hχdet
  have hτ : τ.representation.IsIrreducible :=
    (isIrreducible_twist_iff _ _).mpr hρ
  have hτsup : IsSupercuspidal τ.representation :=
    (isSupercuspidal_twist_iff χdet hχdet hdetKer ρ.representation).mpr hsup
  let η₀ := ω * χ ^ (k + 1)
  have hη₀ : Continuous η₀ := by
    apply continuous_of_continuousAt_one η₀
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    filter_upwards [hnew.mem_nhds (η₀.ker.one_mem)] with a ha
    exact (MonoidHom.mem_ker.mp ha).symm
  let η : Fˣ →ₜ* ℂˣ := ⟨η₀, hη₀⟩
  refine ⟨τ, η, m, hτ, hτsup, hm, ?_, fun a => ?_⟩
  · apply ContinuousMonoidHom.ext
    intro a
    simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun]
    change η₀ a ^ m = 1
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using
      congrArg (fun ψ : Fˣ →* ℂˣ => ψ a) hpow
  · apply LinearMap.ext
    intro x
    have hd : GeneralLinear.determinant (GeneralLinear.scalar (n := k + 1) a) = a ^ (k + 1) := by
      simp [GeneralLinear.determinant, GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
    have hs : ρ.representation (GeneralLinear.scalar (n := k + 1) a) x = (ω a : ℂ) • x :=
      hψZ (scalarZ a) x
    change (χdet (GeneralLinear.scalar (n := k + 1) a) : ℂ) •
      ρ.representation (GeneralLinear.scalar (n := k + 1) a) x = (η a : ℂ) • x
    rw [hs, smul_smul]
    change ((χ (GeneralLinear.determinant (GeneralLinear.scalar (n := k + 1) a)) : ℂ) *
      (ω a : ℂ)) • x = (((ω a) * χ a ^ (k + 1) : ℂˣ) : ℂ) • x
    rw [hd, map_pow, Units.val_mul, mul_comm]

end Langlands.JacquetLanglands
