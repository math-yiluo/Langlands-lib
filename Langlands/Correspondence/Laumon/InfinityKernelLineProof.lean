import Langlands.Correspondence.Laumon.InfinityKernelMonodromy
import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.ArtinSchreierBreakProof

/-!
# Proof that the Fourier kernels at `∞` are character lines of Swan conductor one

This module proves `InfinityKernelLineStatement` of
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties` as `infinityKernelLine`
(Laumon 1987, Exemple (2.1.2.8) and the proof of Proposition (2.3.1.1)). The family of characters
is `a ↦ artinSchreierCharacter k k ψ a`, `σ ↦ ψ(−a_σ)` for `σ u = u + a_σ`, `u^q − u = a/t`
(for `a ≠ 0` the function `a/t` has a pole of order one; for `a = 0` the character is trivial):

* `infinityMonodromy_fourierFibreKernel` (module `InfinityKernelMonodromy`) shows that the local
  monodromy at `∞` of `Lψ(a x)` is a line on which `σ` acts by this character, so it is
  equivalent to the character line (`nonempty_equiv_ladicCharacterLine_of_finrank_eq_one`);
* `artinSchreierCharacter_mul_inv` gives the additivity in `a`;
* `slopeSupport_ladicSwan_artinSchreierCharacter` gives the Swan conductor `1` for `a ≠ 0`.
-/

noncomputable section

universe u v

open AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- A finite representation of rank one on which every `h` acts as multiplication by `χ h` is
equivalent to the character line `ladicCharacterLine χ`. -/
theorem nonempty_equiv_ladicCharacterLine_of_finrank_eq_one {H : Type*} [Group H] {ℓ : ℕ}
    [Fact ℓ.Prime] (A : FiniteRepresentation.{0, _, v} (PadicAlgCl ℓ) H)
    (χ : H →* (PadicAlgCl ℓ)ˣ) (hrank : Module.finrank (PadicAlgCl ℓ) A = 1)
    (hχ : ∀ h v, A.representation h v = (χ h : PadicAlgCl ℓ) • v) :
    Nonempty (FiniteRepresentation.Equiv A (ladicCharacterLine χ)) := by
  let e : A ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_self])
  refine ⟨{ toLinearEquiv := e
            isIntertwining' := fun h => LinearMap.ext fun x => ?_ }⟩
  change e (A.representation h x) = (χ h : PadicAlgCl ℓ) • e x
  rw [hχ, map_smul]

/-- **Laumon (2.1.2.8), (2.3.1.1).** For `ψ ≠ 1`, the local monodromies at `∞` of the Fourier
kernels `Lψ(a x)` are the lines of the Artin–Schreier–Lang characters
`artinSchreierCharacter k k ψ a`, which are additive in `a` and of Swan conductor `1` for
`a ≠ 0`. -/
theorem infinityKernelLine : InfinityKernelLineStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  refine ⟨fun a => artinSchreierCharacter k k ψ a, fun a b => ?_, fun a => ?_, fun a ha => ?_⟩
  · have h := artinSchreierCharacter_mul_inv k k ψ (a + b) b
    rw [add_sub_cancel_right] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  · obtain ⟨hrank, hact⟩ := infinityMonodromy_fourierFibreKernel k ℓ ψ a
    exact nonempty_equiv_ladicCharacterLine_of_finrank_eq_one _ _ hrank hact
  · exact (slopeSupport_ladicSwan_artinSchreierCharacter k k hψ ha).2

end Langlands.Henniart.Laumon
