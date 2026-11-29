import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.ArtinSchreierTraceCover

/-!
# The arithmetic Artin–Schreier sheaf under finite extension of the constant field

For finite fields `k ⊂ k₁`, a prime `ℓ` different from their characteristic and a character
`ψ : k → ℚ̄_ℓ`, the pullback along the base change map `𝔸¹_{k₁} → 𝔸¹_k` of the condensed
Artin–Schreier sheaf of `ψ` is the Artin–Schreier sheaf of `ψ ∘ Tr_{k₁/k}`. The character is
the additive case of Laumon's Frobenius trace formula (1987, (1.1.3.3), p. 139).
The sheaf isomorphism is the coefficient case `Λ = ℚ̲̄_ℓ` of
`nonempty_upperStar_condensedArtinSchreierSheaf_iso`, with the characters of
`condensedFourierCharacter`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The cardinality `q = p^n` of a finite field `k` with `p ≠ ℓ` is a unit in the global
sections of `ℚ̲̄_ℓ`. -/
private theorem isUnit_card_padicAlgCl (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] :
    IsUnit ((Fintype.card k : ℕ) : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  obtain ⟨n, -, hn⟩ := FiniteField.card k (ringChar k)
  rw [hn, Nat.cast_pow]
  exact (isUnit_ringChar_condensed k ℓ).pow _

/-- The character `ψ ∘ Tr_{k₁/k}` with values in the global sections of `ℚ̲̄_ℓ`. -/
theorem condensedFourierCharacter_compTrace (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]
    (ℓ : ℕ) [Fact ℓ.Prime] (ψ : AddChar k (PadicAlgCl ℓ)) :
    (condensedFourierCharacter k ℓ ψ).compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom =
      condensedFourierCharacter k₁ ℓ (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom) :=
  AddChar.ext _ _ fun _ ↦ rfl

/-- The pullback along `𝔸¹_{k₁} → 𝔸¹_k` of the condensed Artin–Schreier sheaf of `ψ` is the
condensed Artin–Schreier sheaf of `ψ ∘ Tr_{k₁/k}`. The map is `fourierLineBaseChange k k₁`
written out. -/
def artinSchreierTraceBaseChangeIso (k k₁ : Type u) [Field k] [Fintype k] [Field k₁]
    [Fintype k₁] [Algebra k k₁] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar k₁ ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))).obj
        (condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj ℓ) k
          (condensedFourierCharacter k ℓ ψ)) ≅
      condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj ℓ) k₁
        (condensedFourierCharacter k₁ ℓ (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom)) :=
  letI := (isUnit_card_padicAlgCl k ℓ).invertible
  letI := (isUnit_card_padicAlgCl k₁ ℓ).invertible
  (nonempty_upperStar_condensedArtinSchreierSheaf_iso (Profinite.padicAlgClRingObj ℓ) k k₁
      (condensedFourierCharacter k ℓ ψ)).some ≪≫
    eqToIso (congrArg (condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj ℓ) k₁)
      (condensedFourierCharacter_compTrace k k₁ ℓ ψ))

end Langlands.Henniart.Laumon
