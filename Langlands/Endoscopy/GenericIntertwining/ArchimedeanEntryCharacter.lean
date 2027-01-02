import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagStabilizer
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactCharacter

/-! # Compact characters of the individual entries of a linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.LocalFactor.Archimedean
  SmoothModel SmoothModel.Component

universe b
namespace FlagPair


variable {n : ℕ} {K : Type} [RCLike K]

private def phases (x : Fin n → Kˣ) : Fin n → K := fun i => (splitPhase (x i) : K)

private def diagonalPhases : (Fin n → Kˣ) →* Matrix (Fin n) (Fin n) K where
  toFun x := Matrix.diagonal (phases x)
  map_one' := by unfold phases; simp [splitPhase_of_norm_one (1 : Kˣ) (by simp)]
  map_mul' x y := by
    rw [Matrix.diagonal_mul_diagonal]
    unfold phases
    simp only [Pi.mul_apply,splitPhase_mul,Units.val_mul]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)

/-- Put the phases of the field units on the diagonal of the zero Levi. -/
def phaseEntries : (Fin n → Kˣ) →ₜ* P.pair.zeroLeviSubgroup where
  toFun x := ⟨diagonalPhases.toHomUnits x,by
    rw [P.mem_zeroLevi_iff_norm completeLabel_strictMono.injective hd,hu,MonoidHom.id_apply]
    change (Matrix.diagonal (phases x)).IsDiag ∧ ∀ i, ‖Matrix.diagonal (phases x) i i‖ = 1
    exact ⟨Matrix.isDiag_diagonal _,fun i => by rw [Matrix.diagonal_apply_eq]; exact splitPhase_norm _⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  continuous_toFun := by
    have h : Continuous (diagonalPhases (n := n) (K := K)) :=
      Continuous.matrix_diagonal (continuous_pi fun i =>
        Units.continuous_val.comp (continuous_splitPhase.comp (continuous_apply i)))
    exact (Units.continuous_iff.mpr ⟨h,h.comp continuous_inv⟩ :
      Continuous (diagonalPhases (n := n) (K := K)).toHomUnits).subtype_mk _

theorem phaseEntries_eq (g : P.pair.zeroLeviSubgroup) (x : Fin n → Kˣ)
    (hx : g.val.val = Matrix.diagonal (fun k => (x k : K))) : P.phaseEntries hu hd x = g := by
  have h := ((P.mem_zeroLevi_iff_norm completeLabel_strictMono.injective hd g).mp g.property).2
  rw [hu,MonoidHom.id_apply,hx] at h
  apply Subtype.ext
  apply Units.ext
  change Matrix.diagonal (phases x) = g.val.val
  rw [hx]
  congr 1
  funext i
  have hi := h i
  rw [Matrix.diagonal_apply_eq] at hi
  exact congrArg Units.val (splitPhase_of_norm_one (x i) hi)

variable {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup}
  (hi : (onZero π).IsIrreducible) (hv : (onZero π).IsUnitary)

/-- The character of the diagonal phases, extended trivially across positive scalings. -/
def phaseCharacter : (Fin n → Kˣ) →ₜ* ℂ :=
  (P.zeroCharacter completeLabel_strictMono.injective hi hv).comp (P.phaseEntries hu hd)

/-- Restrict to one coordinate, with all other entries equal to one. -/
def entryCharacter (i : Fin n) : Kˣ →ₜ* ℂˣ :=
  let c : Kˣ →ₜ* ℂ := (P.phaseCharacter hu hd hi hv).comp
    ⟨MonoidHom.mulSingle (fun _ : Fin n => Kˣ) i,continuous_mulSingle (A := fun _ : Fin n => Kˣ) i⟩
  ⟨c.toMonoidHom.toHomUnits,Units.isEmbedding_val₀.continuous_iff.mpr c.continuous⟩

theorem entryCharacter_phase (i : Fin n) (x : Kˣ) :
    P.entryCharacter hu hd hi hv i (splitPhase x) = P.entryCharacter hu hd hi hv i x := by
  apply Units.ext
  change P.zeroCharacter completeLabel_strictMono.injective hi hv
      (P.phaseEntries hu hd (Pi.mulSingle i (splitPhase x))) =
    P.zeroCharacter completeLabel_strictMono.injective hi hv (P.phaseEntries hu hd (Pi.mulSingle i x))
  congr 1
  apply Subtype.ext
  apply Units.ext
  change Matrix.diagonal (phases (Pi.mulSingle i (splitPhase x))) =
    Matrix.diagonal (phases (Pi.mulSingle i x))
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [phases,splitPhase_of_norm_one _ (splitPhase_norm x)]
  simp [phases,Pi.mulSingle_eq_of_ne hk]

theorem hasEntryCharacters : P.HasEntryCharacters (onZero π) (P.entryCharacter hu hd hi hv) := by
  intro g x hx ℓ u
  rw [P.flagCharacter_onZero completeLabel_strictMono.injective hi hv, map_smul,smul_eq_mul]
  congr 1
  change P.zeroCharacter completeLabel_strictMono.injective hi hv g =
    ∏ i, P.phaseCharacter hu hd hi hv (Pi.mulSingle i (x i))
  rw [← map_prod,Finset.univ_prod_mulSingle]
  change _ = P.zeroCharacter completeLabel_strictMono.injective hi hv (P.phaseEntries hu hd x)
  rw [P.phaseEntries_eq hu hd g x hx]

end FlagPair

variable {n : ℕ}

private theorem real_phase_data (η : ℝˣ →ₜ* ℂˣ) (he : ∀ x, η (splitPhase x) = η x) :
    ∃ d : RealCharacterData, d.exponent = 0 ∧ d.character = η := by
  obtain ⟨n,_,hc⟩ := exists_realCharacterParameters η
  refine ⟨⟨η,n,0,?_⟩,rfl,rfl⟩
  intro x
  have h1 : |(splitPhase x : ℝ)| = 1 := splitPhase_norm x
  rw [← he x,hc,h1,div_one,Complex.ofReal_one,Complex.one_cpow,splitPhase_val,Complex.cpow_zero]
  rfl

private theorem complex_phase_data (η : ℂˣ →ₜ* ℂˣ) (he : ∀ x, η (splitPhase x) = η x) :
    ∃ d : ComplexCharacterData, d.exponent = 0 ∧ d.character = η := by
  obtain ⟨n,_,hc⟩ := exists_complexCharacterParameters η
  refine ⟨⟨η,n,0,?_⟩,rfl,rfl⟩
  intro x
  rw [← he x,hc,splitPhase_norm,Complex.ofReal_one,div_one,Complex.one_cpow,splitPhase_val,
    mul_zero,Complex.cpow_zero]
  rfl

theorem glReal_entryCharacters {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    ∃ δ : Fin n → RealCharacterData, (∀ k, (δ k).exponent = 0) ∧
      (glRealComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character) := by
  let P := glRealComplete n
  have hi' := (P.phaseParameter_spec hi hu).1.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  choose δ hδ e using fun i => real_phase_data _ (P.entryCharacter_phase rfl rfl hi' hu' i)
  refine ⟨δ,hδ,?_⟩
  rw [funext e]
  exact P.hasEntryCharacters rfl rfl hi' hu'

theorem glComplex_entryCharacters {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    ∃ δ : Fin n → ComplexCharacterData, (∀ k, (δ k).exponent = 0) ∧
      (glComplexComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character) := by
  let P := glComplexComplete n
  have hi' := (P.phaseParameter_spec hi hu).1.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  choose δ hδ e using fun i => complex_phase_data _ (P.entryCharacter_phase rfl rfl hi' hu' i)
  refine ⟨δ,hδ,?_⟩
  rw [funext e]
  exact P.hasEntryCharacters rfl rfl hi' hu'

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
