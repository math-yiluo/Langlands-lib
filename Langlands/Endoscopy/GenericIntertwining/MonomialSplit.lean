import Langlands.Endoscopy.GenericIntertwining.InversionSign
import Langlands.Endoscopy.SL2ShahidiProof
import Langlands.Endoscopy.SU21.InductionProof

/-! # The opposite pinning in split rank one under restriction of scalars -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.InversionField

open MeasureTheory Filter HarmonicAnalysis Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem
open scoped _root_.Topology

universe u

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (A : Extension K)
    (e : ReciprocityFamily K) (ε : Assignment.{u,u} K) (hε : IsSystem K e ε)
    (ψ : AdditiveCharacter K A) (μ : SelfDualMeasure K A ψ)
    (ν : ∀ k : InversionField K A, SelfDualMeasure K k.val
      (traceCharacter K A k.val k.property ψ))
    (F : InversionField K A)

/-- One monomial summand of the dual action, induced from the field of a block. -/
def monomial (χ : FieldCharacter K F.val) (i : ℕ) (hi : 0 < i) : ShahidiGrade where
  weight := i
  positive := hi
  gamma := SU21.inducedGamma K e ε A F.val F.property ψ μ.val χ

/-- Both definitions take a quotient at the positive half twist. -/
theorem constants_eq_tower :
    (constants K A e ε hε ψ μ ν F : ℂ) =
      SU21.towerLambda K e ε A F.val F.property ψ μ.val (ν F).val := by
  unfold constants extensionLambda SU21.towerLambda
  rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rfl

theorem monomial_eval (χ : FieldCharacter K F.val) (i : ℕ) (hi : 0 < i) (s : ℂ) :
    (monomial K A e ε ψ μ F χ i hi).eval s =
      (constants K A e ε hε ψ μ ν F : ℂ) *
        TateRecovery.tateGamma (fieldData K F.val) χ (traceCharacter K A F.val F.property ψ)
          (ν F).val (i * s) := by
  rw [constants_eq_tower]
  exact ((SU21.inductionStatement K).2 e ε hε A F.val F.property ψ μ.val (ν F).val).2.1 χ _

variable (x : ArthurLine (InversionField K A))

/-- The inverse Weyl factor cancels the induction factor before specializing
the spectral parameter. -/
theorem split_eq (hr : x.roots = [.sl F]) (χ : FieldCharacter K F.val) (d z : ℂ) :
    x.shahidi (constants K A e ε hε ψ μ ν) [monomial K A e ε ψ μ F χ 1 one_pos] d z =
      TateRecovery.tateGamma (fieldData K F.val) χ (traceCharacter K A F.val F.property ψ)
        (ν F).val (d * z) := by
  simp only [ArthurLine.shahidi, ArthurLine.weyl, hr, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, RankOneFields.factor,
    monomial_eval K A e ε hε ψ μ ν, Nat.cast_one, one_mul, inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- With the representative of the opposite pinning, pull the conjugate
character through the trace in the grade as well as the Weyl factor. -/
theorem split_conjugate_eq (hr : x.roots = [.sl F]) (χ : FieldCharacter K F.val) (d z : ℂ) :
    x.shahidi (conjugate K A e ε hε ψ μ ν)
      [monomial K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ) F χ 1 one_pos] d z =
      TateRecovery.tateGamma (fieldData K F.val) χ
        (oppositeCharacter K F.val (traceCharacter K A F.val F.property ψ)) (ν F).val (d * z) := by
  rw [← trace_oppositeCharacter]
  exact split_eq K A e ε hε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
    (fun k => oppositeTraceMeasure K A k.val k.property ψ (ν k)) F x hr χ d z

open SL2 in
/-- The unique scalar on the convergence strip for the actual Shahidi
integral, and its equation on continued families at every germ. -/
theorem split_coefficient (hr : x.roots = [.sl F]) :
    letI := (fieldData K F.val).topology
    letI := (fieldData K F.val).valuativeRel
    letI := (fieldData K F.val).localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
    letI := borel F.val.field
    letI : BorelSpace F.val.field := ⟨rfl⟩
    ∀ χ : FieldCharacter K F.val, (∀ a, ‖(χ a : ℂ)‖ = 1) →
      let φ := traceCharacter K A F.val F.property ψ
      let dx := (ν F).val
      let C := x.shahidi (conjugate K A e ε hε ψ μ ν)
        [monomial K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ) F χ 1 one_pos] 1
      (∀ s : ℂ, 0 < s.re → s.re < 1 → C s ≠ 0 ∧ ∀ c : ℂ,
        (∀ f, IsSection χ s f → LocalCoefficientAt c (omega φ dx f)
          (stableOmega φ dx (shahidiJ dx f))) ↔ c = C s) ∧
      ∀ f, IsFamily χ f → ∀ z : ℂ, LocalCoefficientGerm C (fun s => stableOmega φ dx (f s))
        (fun s => stableOmega φ dx ((χ (-1) : ℂ) • continuedJ (fieldData K F.val) χ dx s (f s))) z := by
  let := (fieldData K F.val).topology
  let := (fieldData K F.val).valuativeRel
  let := (fieldData K F.val).localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := borel F.val.field
  let : BorelSpace F.val.field := ⟨rfl⟩
  intro χ hχ
  let φ := traceCharacter K A F.val F.property ψ
  let dx := (ν F).val
  obtain ⟨-, -, -, hlam, -, hscale, hstrip, -, hfam, -⟩ :=
    shahidiStatement _ (fieldData K F.val) χ φ dx hχ (ν F).property
  have hC := (coefficient _ (fieldData K F.val) χ φ dx hχ (ν F).property).1
  dsimp only
  simp only [split_conjugate_eq K A e ε hε ψ μ ν F x hr, one_mul]
  rw [hlam, inv_one] at hscale hfam hstrip
  simp only [one_mul] at hscale hfam hstrip
  constructor
  · intro s hs hs'
    obtain ⟨hn, -, hu⟩ := hC s hs hs'
    refine ⟨?_, fun c => ⟨fun h => ?_, fun hc f hf => ?_⟩⟩
    · rw [show oppositeCharacter K F.val φ = φ.scale (-1) from rfl, hscale]
      exact mul_ne_zero (Units.ne_zero _) hn
    · have he : c * (χ (-1) : ℂ) = TateRecovery.tateGamma (fieldData K F.val) χ φ dx s := by
        apply (hu _).mp
        intro f hf
        have hh := h f hf
        unfold LocalCoefficientAt at hh
        rw [shahidiJ_eq dx hf, stableOmega_smul, ← mul_assoc] at hh
        exact hh
      rw [show oppositeCharacter K F.val φ = φ.scale (-1) from rfl, hscale,
        ← he, mul_left_comm, quasicharacter_neg_one_mul_self, mul_one]
    · rw [hc]
      exact (hstrip s hs f hf).2.2 hs'
  · intro f hf z
    filter_upwards [hfam f hf z] with s hs
    rw [split_conjugate_eq K A e ε hε ψ μ ν F x hr, one_mul]
    exact hs

end Langlands.Endoscopy.GenericIntertwining.InversionField
