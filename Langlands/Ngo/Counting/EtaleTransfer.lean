import Langlands.Ngo.Counting.LatticeTransition
import Langlands.Ngo.Counting.SchemeTrace

/-! # Finite étale descent of the compactly supported character spaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- The cohomological pullback for the geometric base change of a proper map. -/
def geometricCompactMap (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    {Y' Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (r : Y' ⟶ Y) [IsProper r.left] (i : ℤ) :=
  compactMap ℓ i ((geometricBaseChange k (AlgebraicClosure k)).map r)

/-- For an equivariant finite étale kernel torsor, pullback identifies the
cohomology of the base with kernel invariants. Its inverse on character
subspaces is canonical and intertwines the restricted Frobenius operators. -/
def EtaleTransferStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (Q' Q : CommGroupScheme (Spec (.of k))) (f : Q'.toGrp ⟶ Q.toGrp)
    [AlgebraicGeometry.IsFinite f.hom.hom.left] [Etale f.hom.hom.left]
    [Surjective f.hom.hom.left] (Y' Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b' : SchemeAction Q'.toGrp Y') (b : SchemeAction Q.toGrp Y)
    (r : Y' ⟶ Y) [AlgebraicGeometry.IsFinite r.left],
    IsActionMap b' b f r → IsKernelTorsor b' f r →
    let h := geometricHom k Q' Q f
    (∀ i : ℤ,
      let t := geometricCompactMap ℓ k r i
      Function.Injective t ∧
      (∀ v, v ∈ LinearMap.range t ↔ ∀ p ∈ h.ker, compactTranslation ℓ k Q' b' i p v = v) ∧
      (∀ p v, t (compactTranslation ℓ k Q b i (h p) v) = compactTranslation ℓ k Q' b' i p (t v)) ∧
      ∀ v, t (compactFrobenius ℓ Y i v) = compactFrobenius ℓ Y' i (t v)) ∧
    ∀ χ : geometricPoints k Q →* (PadicAlgCl ℓ)ˣ,
      let χ' := χ.comp h
      ∃ e : ∀ i : ℤ, compactCharacterSpace ℓ k Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
          compactCharacterSpace ℓ k Q b χ i,
        (∀ i v, geometricCompactMap ℓ k r i (e i v).val = v.val) ∧
        ∀ (F' : CharacterOperators ℓ k Q' b' χ') (F : CharacterOperators ℓ k Q b χ),
          IsCharacterFrobenius ℓ k Q' b' χ' F' → IsCharacterFrobenius ℓ k Q b χ F →
          ∀ i v, e i (F' i v) = F i (e i v)

end Langlands.Ngo.Counting
