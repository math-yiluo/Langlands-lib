import Langlands.Endoscopy.Rigid.Global.ThetaResolution
import Langlands.Endoscopy.Rigid.ClassMap.Surjective

/-! # A finite level for a global two-cocycle and its character values -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta

open ProfiniteCohomology Galois GaloisCohomology Multiplicative
open scoped Classical

universe u v

variable {F : Type u} [Field F] [NumberField F] {i : Index F}
  {A : Type v} [CommGroup A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A]

local notation "Q" => i.level.Quot
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The level kills the coefficient group and realizes both the cocycle and
all evaluations of characters over its splitting field. -/
structure Splitting (i : Index F) (c : Γ × Γ → A) : Prop where
  kill : ∀ a : A, a ^ i.level.order.val = 1
  act : ∀ σ ∈ (i.level.subgroup : Subgroup Γ), ∀ a : A, σ • a = a
  fix : ∀ σ ∈ (i.level.subgroup : Subgroup Γ), ∀ (χ : A →* Kˣ) a, σ • χ a = χ a
  factor : ∀ σ τ σ' τ', i.quotient σ = i.quotient σ' → i.quotient τ = i.quotient τ' →
    c (σ, τ) = c (σ', τ')

theorem exists_splitting [Finite A] (T : Tower F) (hA : ∀ a : A, IsLocallyConstant fun σ : Γ => σ • a)
    (c : discreteCocycles Γ A) : ∃ j, Splitting (T.stage j) c.val := by
  have : Finite (A →* Kˣ) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A K).some.injective
  let f : (Fin 2 → Γ) → A × (A → A) × ((A →* Kˣ) → A → Kˣ) :=
    fun x => (c.val (x 0, x 1), fun a => x 0 • a, fun χ a => x 0 • χ a)
  have hf : IsLocallyConstant f := by
    refine IsLocallyConstant.prodMk ?_ (IsLocallyConstant.prodMk ?_ ?_)
    · exact c.property.1.comp_continuous (f := fun x : Fin 2 → Γ => (x 0, x 1))
        ((continuous_apply 0).prodMk (continuous_apply 1))
    · exact isLocallyConstant_pi_of_forall fun a => (hA a).comp_continuous (continuous_apply 0)
    · apply isLocallyConstant_pi_of_forall
      intro χ
      apply isLocallyConstant_pi_of_forall
      intro a
      have h : IsLocallyConstant fun σ : Γ => σ • χ a :=
        (isLocallyConstant_apply (unitsModule F K) (Additive.ofMul (χ a))).comp Additive.toMul
      exact h.comp_continuous (continuous_apply 0)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_pi_of_isLocallyConstant hf
  obtain ⟨j, hj⟩ := T.covers ⟨⟨U, ⟨Nat.card A, Nat.card_pos⟩⟩, ∅⟩
  have h (σ τ σ' τ' : Γ) (hσ : σ⁻¹ * σ' ∈ U) (hτ : τ⁻¹ * τ' ∈ U) :
      f ![σ, τ] = f ![σ', τ'] := hU _ _ fun k => by fin_cases k <;> assumption
  have h1 (σ : Γ) (hσ : σ ∈ ((T.stage j).level.subgroup : Subgroup Γ)) :
      f ![σ, 1] = f ![1, 1] := by
    symm
    exact h _ _ _ _ (by rw [inv_one, one_mul]; exact hj.1.1 hσ) (by simp)
  refine ⟨j, fun a => ?_, fun σ hσ a => ?_, fun σ hσ χ a => ?_, fun σ τ σ' τ' hσ hτ => ?_⟩
  · obtain ⟨m, hm⟩ := hj.1.2
    change (T.stage j).level.order.val = Nat.card A * m at hm
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  · simpa [f] using congrArg (fun p => p.2.1 a) (h1 σ hσ)
  · simpa [f] using congrArg (fun p => p.2.2 χ a) (h1 σ hσ)
  · exact congrArg Prod.fst (h σ τ σ' τ' (hj.1.1 (QuotientGroup.eq.mp hσ))
      (hj.1.1 (QuotientGroup.eq.mp hτ)))

namespace Splitting

variable {c : Gal(AlgebraicClosure F/F) × Gal(AlgebraicClosure F/F) → A} (H : Splitting i c)

omit [NumberField F] in
private def dual (F : Type u) [Field F] (A : Type v) [CommGroup A]
    [MulDistribMulAction Gal(AlgebraicClosure F/F) A] :
    Gal(AlgebraicClosure F/F) →* MulAut (A →* (AlgebraicClosure F)ˣ) where
  toFun σ := {
    toFun := twistCharacter σ⁻¹
    invFun := twistCharacter σ
    left_inv χ := by ext a : 1; simp only [twistCharacter_apply, inv_inv, inv_smul_smul]
    right_inv χ := by ext a : 1; simp only [twistCharacter_apply, inv_inv, smul_inv_smul]
    map_mul' χ ψ := by ext a : 1; simp [twistCharacter_apply, smul_mul'] }
  map_one' := by
    ext χ a : 2
    change twistCharacter (1 : Gal(AlgebraicClosure F/F))⁻¹ χ a = χ a
    simp [twistCharacter_apply]
  map_mul' σ τ := by
    ext χ a : 2
    change twistCharacter (σ * τ)⁻¹ χ a = twistCharacter σ⁻¹ (twistCharacter τ⁻¹ χ) a
    simp [twistCharacter_apply, mul_smul]

/-- The induced action of the finite quotient on the character group. -/
def characterAction : Q →* MulAut (A →* Kˣ) :=
  QuotientGroup.lift _ (dual F A) (by
    intro σ hσ
    change dual F A σ = 1
    ext χ a : 2
    change twistCharacter σ⁻¹ χ a = χ a
    rw [twistCharacter_apply, inv_inv, H.act _ (Subgroup.inv_mem _ hσ), H.fix _ hσ])

omit [NumberField F] in
theorem characterAction_apply (σ : Γ) (χ : A →* Kˣ) (a : A) :
    H.characterAction (i.quotient σ) χ (σ • a) = σ • χ a := by
  change twistCharacter σ⁻¹ χ (σ • a) = σ • χ a
  rw [twistCharacter_apply, inv_inv, inv_smul_smul]

include H in
theorem presentation [Finite A] :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : DistribMulAction Q X),
      Module.Free ℤ X ∧ Module.Finite ℤ X ∧
      ∃ R : Presentation Q K A i.level.order.val X, ∀ (σ : Γ) (x : X) (a : A),
        R.char (ofAdd (i.quotient σ • x)) (σ • a) = σ • R.char (ofAdd x) a := by
  obtain ⟨X, hX, hQ, hfree, hfg, R, he⟩ := exists_presentation H.characterAction H.kill
  refine ⟨X, hX, hQ, hfree, hfg, R, fun σ x a => ?_⟩
  rw [he, H.characterAction_apply]

end Splitting
end Langlands.Endoscopy.Rigid.Global.Theta
