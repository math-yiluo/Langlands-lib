import Langlands.AbelianScheme.Tate.AbelianModelFrobenius

/-! # A common Frobenius power for a split semiabelian presentation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Tate.PrimeAdic
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme.SplitSemiabelianPresentation

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]

private theorem compatiblePowers (M : IntermediateField F k) [Finite M]
    (L : IntermediateField M k) [Finite L] :
    ∃ n r : ℕ, 0 < n ∧ 0 < r ∧ Nat.card F ^ n = Nat.card M ^ r ∧
      (arithmeticFrobeniusTest F k ^ n).asHom.left = (arithmeticFrobeniusTest M k ^ r).asHom.left ∧
      (arithmeticFrobeniusTest M k ^ r).asHom.left ≫ Spec.algebraMap L k = Spec.algebraMap L k := by
  let r := Module.finrank M L
  let n := Module.finrank F M * r
  have hr : 0 < r := Module.finrank_pos
  have he : Nat.card F ^ n = Nat.card M ^ r := by
    rw [show n = Module.finrank F M * r from rfl, pow_mul, ← Module.natCard_eq_pow_finrank]
  refine ⟨n, r, Nat.mul_pos Module.finrank_pos hr, hr, he, ?_⟩
  obtain ⟨φ, hφ, hf⟩ := arithmeticFrobeniusTest_pow_left F k n
  obtain ⟨ψ, hψ, hg⟩ := arithmeticFrobeniusTest_pow_left M k r
  rw [hφ, hψ]
  constructor
  · rw [show φ = ψ from RingHom.ext fun x => by rw [hf, hg, he]]
  · rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ext x
    let := Fintype.ofFinite L
    rw [RingHom.comp_apply, hg, ← map_pow, show Nat.card M ^ r = Nat.card L from
      (Module.natCard_eq_pow_finrank (K := M) (V := L)).symm,
      Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem toricPower {I : Type u} [Finite I]
    {X : Grp (Over (Spec (.of k)))} [IsCommMonObj X.X]
    (e : X ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj (splitTorus (Spec (.of F)) I))
    (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (x : Rational X (Over.mk (𝟙 _)) ℓ) :
    modelTateAction e ℓ (arithmeticFrobeniusTest F k ^ r).asHom x = Nat.card F ^ r • x := by
  rw [modelTateAction_pow]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, modelTateAction_arithmeticFrobeniusTest_splitTorus,
      ih, smul_smul, pow_succ']

variable {J : CommGroupScheme (Spec (.of k))} (P : SplitSemiabelianPresentation J)
  {H : Grp (Over (Spec (.of F)))} (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H)
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "o" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "T" => modelTateAction j ℓ (CategoryTheory.End.asHom (arithmeticFrobeniusTest F k))
local notation "ι" => rationalMap o ℓ (toricHom P)
local notation "π" => rationalMap o ℓ (CommGroupScheme.groupHom (quotientMap P))

/-- A positive power acts by the corresponding field size on the toric image and
induces a scheme Frobenius power on the abelian part with the same field size. -/
def HasModelFrobeniusPower : Prop :=
  ∃ (M : IntermediateField F k) (_ : Finite M) (A : AbelianScheme (Spec (.of M)))
    (w : Rational P.quotient.toGrp o ℓ ≃ₗ[ℚ_[ℓ]] Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure M) ℓ)
    (n r : ℕ), 0 < n ∧ 0 < r ∧ Nat.card F ^ n = Nat.card M ^ r ∧
    (∀ x, (T ^ n) (ι x) = Nat.card F ^ n • ι x) ∧
    (∀ y, w (π ((T ^ n) y)) = (rationalTateFrobenius A ℓ ^ r) (w (π y)))

theorem hasModelFrobeniusPower [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    [Smooth H.X.hom] [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] :
    P.HasModelFrobeniusPower j ℓ := by
  obtain ⟨M, hM, A, e, L, hL, h⟩ := P.hasFiniteFieldTateActions j ℓ
  obtain ⟨n, r, hn, hr, he, hστ, hτ⟩ := compatiblePowers M L
  obtain ⟨ht, ha⟩ := h _ _ hστ hτ
  have : Algebra.IsAlgebraic M k := Algebra.IsAlgebraic.tower_top (K := F) M
  have : IsAlgClosure M k := ⟨inferInstance, inferInstance⟩
  let w := abelianModelTateEquiv (P.quotientModelIso e) ℓ
  refine ⟨M, hM, A, w, n, r, hn, hr, he, ?_, ?_⟩
  · intro x
    have hx := LinearMap.congr_fun ht x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toricPower, map_nsmul, modelTateAction_pow] at hx
    rw [he]
    exact hx.symm
  · intro y
    have hy := LinearMap.congr_fun ha y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, modelTateAction_pow] at hy
    rw [hy]
    exact abelianModelTateEquiv_action_pow (P.quotientModelIso e) ℓ r _

end Langlands.AbelianScheme.SplitSemiabelianPresentation
