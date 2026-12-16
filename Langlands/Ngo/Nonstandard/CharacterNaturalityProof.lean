import Langlands.Ngo.Nonstandard.CharacterNaturality

/-! # Naturality of the character comparison under changes of coefficients -/

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private theorem identifies_tmul {A B : BasedDatum} {ψ : Isogeny A B}
    {R : Type*} [CommRing R] {e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X)}
    (he : IdentifiesCharacters ψ e) (r : R) {x : B.X} {y : A.X}
    (h : ψ.pull (ratMap B.X x) = ratMap A.X y) :
    e (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] y := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, he x y h,
    ← TensorProduct.tmul_eq_smul_one_tmul]

/-- A rationally commuting square of integral maps commutes after changing coefficients
when the second index of the source pair is invertible in the target ring. -/
theorem characterNaturality.{r, s, xC, yC, iD, xD, yD, iA, xA, yA, iB, xB, yB, iC}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}}
    {C : BasedDatum.{iC, xC, yC}} {D : BasedDatum.{iD, xD, yD}}
    (ψ : Isogeny A B) (χ : Isogeny C D) (R : Type r) (S : Type s)
    [CommRing R] [CommRing S] : CharacterNaturalityStatement ψ χ R S := by
  intro hm φ u v hsq e e' he he' z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul r x =>
    -- The second index brings the transported character into the first lattice.
    have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (firstLattice A).nsmul_relIndex_mem hx
    have hxy : ψ.pull (ratMap B.X (secondIndex ψ • x)) = ratMap A.X y := by
      rw [map_nsmul, map_nsmul]
      exact hy.symm
    have huv : χ.pull (ratMap D.X (v (secondIndex ψ • x))) = ratMap C.X (u y) := by
      have h := hsq (ratMap B.X (secondIndex ψ • x))
      rw [hxy] at h
      exact h.symm
    -- Cancel in the target, then move the natural multiple back to the input character.
    apply hm.smul_left_cancel.mp
    simp only [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← TensorProduct.tmul_smul]
    rw [identifies_tmul he r hxy,
      TensorProduct.map_tmul, TensorProduct.map_tmul, identifies_tmul he' _ huv]

end Langlands.Ngo.Nonstandard
