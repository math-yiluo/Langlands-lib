import Langlands.Endoscopy.Weighted.TameChi
import Langlands.Endoscopy.Weighted.TorusPairingCharacter

/-! # Quadratic characters on connecting classes of norm-one tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality RootCharacter

variable {L : Type*} [NormedField L] {τ : L ≃+* L} {hτ : Function.Involutive τ}
  {Γ A B C : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [CommGroup B] [CommGroup C]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] [MulDistribMulAction Γ C]

/-- Geometric norm sequence for a symmetric root orbit. The fixed points of
its last term are the units of the sign-fixed field. -/
structure RootNormSequence (Γ A B C : Type*) [Group Γ] [TopologicalSpace Γ]
    [CommGroup A] [CommGroup B] [CommGroup C] [MulDistribMulAction Γ A]
    [MulDistribMulAction Γ B] [MulDistribMulAction Γ C]
    (τ : L ≃+* L) (hτ : Function.Involutive τ) where
  inc : A →* B
  norm : B →* C
  injective : Function.Injective inc
  equivariant : ∀ σ : Γ, ∀ a, inc (σ • a) = σ • inc a
  natural : ∀ σ : Γ, ∀ b, norm (σ • b) = σ • norm b
  exactness : ∀ b, norm b = 1 ↔ b ∈ inc.range
  lc : ∀ b : B, IsLocallyConstant (fun σ : Γ => σ • b)
  rational : fixedUnits τ →* C
  fixed : ∀ x, ∀ σ : Γ, σ • rational x = rational x
  onto : ∀ c : C, (∀ σ : Γ, σ • c = c) → ∃ x, rational x = c
  lift : fixedUnits τ → B
  norm_lift : ∀ x, norm (lift x) = rational x
  rational_norm : ∀ x, x ∈ (relativeNorm τ hτ).range ↔
    ∃ b : B, (∀ σ : Γ, σ • b = b) ∧ norm b = rational x

namespace RootNormSequence
variable (N : RootNormSequence Γ A B C τ hτ)

private theorem lift_mem (x : fixedUnits τ) (σ : Γ) :
    (N.lift x)⁻¹ * σ • N.lift x ∈ N.inc.range := by
  rw [← N.exactness, map_mul, map_inv, N.natural, N.norm_lift, N.fixed, inv_mul_cancel]

/-- Connecting cocycle, with the convention `b⁻¹ σ(b)` for a lift `b`. -/
def delta (x : fixedUnits τ) : Cocycle Γ A := by
  refine ⟨fun σ => (N.lift_mem x σ).choose, fun σ ρ => N.injective ?_⟩
  dsimp only
  rw [map_mul, N.equivariant, (N.lift_mem x σ).choose_spec,
    (N.lift_mem x ρ).choose_spec, (N.lift_mem x (σ * ρ)).choose_spec,
    smul_mul', smul_inv', mul_smul]
  group

theorem inc_delta (x : fixedUnits τ) (σ : Γ) :
    N.inc ((N.delta x).val σ) = (N.lift x)⁻¹ * σ • N.lift x := (N.lift_mem x σ).choose_spec

theorem delta_lc (x : fixedUnits τ) : IsLocallyConstant (N.delta x).val := by
  classical
  let f := Function.invFun N.inc
  have h : (N.delta x).val = (fun b => f ((N.lift x)⁻¹ * b)) ∘ (fun σ : Γ => σ • N.lift x) := by
    funext σ
    rw [Function.comp_apply, ← N.inc_delta]
    exact (Function.leftInverse_invFun N.injective _).symm
  rw [h]
  exact (N.lc _).comp _

/-- Computing the class with any lift of the same point. -/
theorem class_eq (x : fixedUnits τ) (z : Cocycle Γ A) (hz : IsLocallyConstant z.val)
    (b : B) (hb : N.norm b = N.rational x)
    (he : ∀ σ, N.inc (z.val σ) = b⁻¹ * σ • b) :
    lcClass (N.delta x) (N.delta_lc x) = lcClass z hz := by
  have hm : (N.lift x)⁻¹ * b ∈ N.inc.range := by
    rw [← N.exactness, map_mul, map_inv, N.norm_lift, hb, inv_mul_cancel]
  obtain ⟨a, ha⟩ := hm
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨a, fun σ => N.injective ?_⟩
  rw [he, map_mul, map_mul, map_inv, N.equivariant, ha, N.inc_delta, smul_mul', smul_inv']
  group

/-- The connecting homomorphism on rational points. -/
def connecting : fixedUnits τ →* LocallyConstantH1 Γ A :=
  MonoidHom.mk' (fun x => lcClass (N.delta x) (N.delta_lc x)) (by
    intro x y
    have h : IsLocallyConstant (mulCocycle (N.delta x) (N.delta y)).val :=
      (N.delta_lc x).mul (N.delta_lc y)
    refine N.class_eq _ _ h (N.lift x * N.lift y) (by rw [map_mul, N.norm_lift, N.norm_lift,
      map_mul]) (fun σ => ?_)
    change N.inc ((N.delta x).val σ * (N.delta y).val σ) = _
    rw [map_mul, N.inc_delta, N.inc_delta, smul_mul', mul_inv]
    ac_rfl)

theorem connecting_eq_one (x : fixedUnits τ) :
    N.connecting x = 1 ↔ x ∈ (relativeNorm τ hτ).range := by
  rw [N.rational_norm]
  constructor
  · intro he
    have he' := congrArg Subtype.val he.symm
    change neutral Γ A = Quotient.mk _ (N.delta x) at he'
    obtain ⟨a, ha⟩ := Quotient.exact he'
    refine ⟨N.lift x / N.inc a, fun σ => ?_, ?_⟩
    · have e := congrArg N.inc (ha σ)
      change N.inc ((N.delta x).val σ) = N.inc (a⁻¹ * 1 * σ • a) at e
      rw [N.inc_delta, mul_one, map_mul, map_inv, N.equivariant] at e
      rw [inv_mul_eq_iff_eq_mul] at e
      rw [smul_div', e, ← mul_assoc, mul_div_cancel_right, div_eq_mul_inv]
    · rw [map_div, N.norm_lift, (N.exactness _).mpr ⟨a, rfl⟩, div_one]
  · rintro ⟨b, h, hb⟩
    exact N.class_eq x ⟨fun _ => 1, by simp⟩ (IsLocallyConstant.const _) b hb
      (fun σ => by simp [h])

/-- Hilbert 90 on the middle term suffices for surjectivity. -/
theorem surjective (hB : ∀ z : Cocycle Γ B, IsLocallyConstant z.val →
    ∃ b : B, ∀ σ, z.val σ = b⁻¹ * σ • b) : Function.Surjective N.connecting := by
  rintro ⟨_, z, hz, rfl⟩
  obtain ⟨b, hb⟩ := hB (mapCocycle N.inc N.equivariant z) (hz.comp N.inc)
  have he (σ : Γ) : N.inc (z.val σ) = b⁻¹ * σ • b := hb σ
  have hf (σ : Γ) : σ • N.norm b = N.norm b := by
    have hm := (N.exactness _).mpr ⟨z.val σ, he σ⟩
    rw [map_mul, map_inv, N.natural, inv_mul_eq_one] at hm
    exact hm.symm
  obtain ⟨x, hx⟩ := N.onto _ hf
  exact ⟨x, N.class_eq x z hz b hx.symm he⟩

private theorem character_sign (η : fixedUnits τ →* ℂˣ)
    (hk : ∀ x, x ∈ (relativeNorm τ hτ).range → η x = 1) (x : fixedUnits τ)
    (hx : η x ≠ 1) : η x = -1 := by
  have he : η x ^ 2 = 1 := by
    rw [← map_pow]
    exact hk _ ⟨x.val, relativeNorm_fixed τ hτ x⟩
  have hs : (η x : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
  exact Units.val_eq_neg_one.mp ((sq_eq_one_iff.mp hs).resolve_left (fun h => hx (Units.ext h)))

/-- A nontrivial character of the cohomology of the norm-one torus
pulls back to the quadratic character. -/
theorem character (hB : ∀ z : Cocycle Γ B, IsLocallyConstant z.val →
    ∃ b : B, ∀ σ, z.val σ = b⁻¹ * σ • b)
    (η : fixedUnits τ →* ℂˣ) (hk : ∀ x, η x = 1 ↔ x ∈ (relativeNorm τ hτ).range)
    (χ : LocallyConstantH1 Γ A →* ℂˣ) (hχ : χ ≠ 1) : χ.comp N.connecting = η := by
  let ψ := χ.comp N.connecting
  have hψ (x) (hx : x ∈ (relativeNorm τ hτ).range) : ψ x = 1 := by
    rw [show ψ x = χ (N.connecting x) from rfl, (N.connecting_eq_one x).mpr hx, map_one]
  have hne : ∃ y, ψ y ≠ 1 := by
    by_contra! h
    apply hχ
    ext z
    obtain ⟨y, rfl⟩ := N.surjective hB z
    exact congrArg Units.val (h y)
  obtain ⟨y, hy⟩ := hne
  have hy' : η y ≠ 1 := fun h => hy (hψ y ((hk y).mp h))
  apply MonoidHom.ext
  intro x
  change ψ x = η x
  by_cases hx : η x = 1
  · exact (hψ _ ((hk x).mp hx)).trans hx.symm
  have hs := character_sign η (fun a => (hk a).mpr)
  have hm : ψ (x * y) = 1 := by
    apply hψ
    rw [← hk, map_mul, hs x hx, hs y hy', neg_mul_neg, one_mul]
  rw [map_mul, character_sign ψ hψ y hy] at hm
  rw [hs x hx, eq_inv_of_mul_eq_one_left hm, inv_neg, inv_one]

/-- Evaluation in the ambient torus complex after including the norm-one torus. -/
theorem pair_delta {W U V U' V' : Type*} [Group W] [CommGroup U] [CommGroup V]
    [CommGroup U'] [CommGroup V'] {X : TorusComplex Γ U V} {Y : TorusComplex W U' V'}
    (j : KernelTorusMap A X) (P : TorusComplex.Pairing X Y) {z : (W → U') × V'}
    (hz : Y.IsCycle z) (hj : j.character P hz ≠ 1)
    (hB : ∀ b : Cocycle Γ B, IsLocallyConstant b.val → ∃ y : B, ∀ σ, b.val σ = y⁻¹ * σ • y)
    (η : fixedUnits τ →* ℂˣ) (hk : ∀ x, η x = 1 ↔ x ∈ (relativeNorm τ hτ).range)
    (x : fixedUnits τ) : P.pair (j.push (N.delta x)) z = η x := by
  rw [← j.character_class P hz _ (N.delta_lc x)]
  exact DFunLike.congr_fun (N.character hB η hk _ hj) x

end RootNormSequence
end Langlands.Endoscopy.Weighted
