import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonalAction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLComparison

/-! # Ordinary and twisted return on full diagonal characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.NormalizedIntertwining.Archimedean
  SmoothModel SmoothModel.Component SelfDualBlocks

universe b

variable {n : ℕ} {K : Type} [RCLike K]

/-- The ordinary or twisted stability test on the full field characters. -/
def CharacterReturn (χ : Fin n → Kˣ →ₜ* ℂˣ) (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i x, χ i x = χ (p i) x) ∨
    ∃ σ : K ≃ₐ[ℝ] K, Function.Involutive σ ∧
      ∀ i x, χ i (Units.map σ.toMonoidHom x⁻¹) = χ (p i).rev x

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)

theorem diagonalEntries_surjective : Function.Surjective (P.diagonalEntries hu) := by
  intro g
  have hg := (P.complete_levi g.val).mp g.property
  rw [hu,MonoidHom.id_apply] at hg
  have h (i : Fin n) : g.val.val i i * (g.val⁻¹).val i i = 1 := by
    have he : g.val.val * (g.val⁻¹).val = 1 := g.val.val_inv
    rw [← hg.diagonal_diag] at he
    simpa only [Matrix.diagonal_mul,Matrix.diag_apply,Matrix.one_apply_eq] using
      congrArg (fun M => M i i) he
  refine ⟨fun i => ⟨_,_,h i,(mul_comm _ _).trans (h i)⟩,?_⟩
  exact Subtype.ext (Units.ext hg.diagonal_diag)

variable {p : Equiv.Perm (Fin n)} {w : WeylLift P.pair P.pair} (hw : w.rep = titsLift K p)

include hw in
theorem tits_diagonalEntries (x : Fin n → Kˣ) :
    w.leviConjugation (P.diagonalEntries hu x) = P.diagonalEntries hu (fun i => x (p i)) := by
  apply Subtype.ext
  change w.rep⁻¹ * (P.diagonalEntries hu x).val * w.rep = _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, hw, linearTits_eq]
  apply Units.ext
  change Matrix.diagonal (fun i => (x i : K)) * _ =
    _ * Matrix.diagonal (fun i => (x (p i) : K))
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, monomial_apply]
  by_cases e : i = p j <;> simp [e,mul_comm]

include hw in
theorem twisted_diagonalEntries (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ) (x : Fin n → Kˣ) :
    w.twistedLevi (LinearPinning.inverseTwist σ hσ P hu hd) (P.diagonalEntries hu x) =
      P.diagonalEntries hu (fun i => Units.map σ.toMonoidHom (x (p i).rev)⁻¹) := by
  let y := fun i : Fin n => Units.map σ.toMonoidHom (x i.rev)⁻¹
  refine Eq.trans ?_ (P.tits_diagonalEntries hu hw y)
  apply congrArg w.leviConjugation
  apply Subtype.ext
  change LinearPinning.twist n σ hσ (P.diagonalEntries hu x).val = (P.diagonalEntries hu y).val
  apply Units.ext
  change LinearPinning.adjoint n σ hσ (Matrix.diagonal (fun i => ((x i)⁻¹ : Kˣ).val)) =
    Matrix.diagonal (fun i => (y i : K))
  rw [LinearPinning.adjoint_diag σ hσ (Matrix.isDiag_diagonal _)]
  simp only [Matrix.diagonal_apply_eq]
  rfl

variable {P} {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup}
  {χ : Fin n → Kˣ →ₜ* ℂˣ} (hi : π.IsIrreducible) (hv : π.IsUnitary)

include hi hv in
theorem HasDiagonalCharacters.equivalent_iff (h : P.HasDiagonalCharacters π χ)
    (f : P.pair.leviSubgroup →ₜ* P.pair.leviSubgroup) (q : Equiv.Perm (Fin n))
    (τ : Kˣ → Kˣ) (hτ : τ 1 = 1)
    (hf : ∀ x, f (P.diagonalEntries hu x) = P.diagonalEntries hu (fun i => τ (x (q i)))) :
    π.IsEquivalent (π.comap f.toMonoidHom f.continuous) ↔ ∀ i x, χ i (τ x) = χ (q i) x := by
  have hi' := (P.phaseParameter_spec hi hv).1.irreducible hi
  have hv' : (onZero π).IsUnitary := fun m => hv ⟨m,m.property.1⟩
  let c := P.flagCharacter completeLabel_strictMono.injective hi' hv'
  have hc (x : Fin n → Kˣ) : c (P.diagonalEntries hu x) = ∏ i, (χ i (x i) : ℂ) :=
    P.flagCharacter_eq completeLabel_strictMono.injective hi' hv' (h _ x rfl)
  rw [P.equivalent_iff_flagCharacter completeLabel_strictMono.injective hi' hv']
  change (∀ m, c (f m) = c m) ↔ _
  rw [(P.diagonalEntries_surjective hu).forall]
  simp only [hf,hc]
  constructor
  · intro he i a
    have e := he (Pi.mulSingle (q i) a)
    rw [Fintype.prod_eq_single i, Fintype.prod_eq_single (q i)] at e
    · exact Units.ext (by simpa using e)
    · intro j hj
      simp [Pi.mulSingle_eq_of_ne hj]
    · intro j hj
      simp [Pi.mulSingle_eq_of_ne (q.injective.ne hj),hτ]
  · intro he x
    simp only [he]
    exact Equiv.prod_comp q (fun i => (χ i (x i) : ℂ))

include hi hv hw in
theorem HasDiagonalCharacters.returns_iff (h : P.HasDiagonalCharacters π χ) :
    P.Returns hu hd π w ↔ CharacterReturn χ p := by
  unfold Returns CharacterReturn
  apply or_congr
  · exact h.equivalent_iff hu hi hv w.leviConjugation p id rfl (P.tits_diagonalEntries hu hw)
  · apply exists_congr
    intro σ
    rw [← exists_prop]
    apply exists_congr
    intro hσ
    exact h.equivalent_iff hu hi hv (w.twistedLevi (LinearPinning.inverseTwist σ hσ P hu hd))
      (p.trans Fin.revPerm) (fun x => Units.map σ.toMonoidHom x⁻¹) (by simp)
      (P.twisted_diagonalEntries hu hd hw σ hσ)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
