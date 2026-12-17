import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.GroupScheme.GaloisPointDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Frobenius-periodic points of affine groups -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open IntermediateField Function Endoscopy.TwistedConjugacy

universe u

/-- Under fixed scalar descent, extension of coefficients embeds inertia
invariants into the points over the larger field, compatibly with Frobenius
and with descent of points of every positive period. -/
def PeriodicPointsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (I : Subgroup Gal(K/F)) [I.Normal] (Fr : Gal(K/F)), IsFrobeniusLift I Fr →
    let U := fixedField I
    ∀ (E : Type u) [Field E] [Algebra F E] (j : U →ₐ[F] E) (σ : Gal(E/F)),
      (∀ a, j (Fr.restrictNormal U a) = σ (j a)) →
      (∀ x, σ x = x → ∃ a, j a = x) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left],
        let A := fixedGroup I (G.affinePoints (CommAlgCat.of F K))
        let R := G.affinePoints (CommAlgCat.of F E)
        let s := MulDistribMulAction.toMulEquiv R σ
        ∃! J : A →* R,
          (∀ a, ∃ p : G.affinePoints (CommAlgCat.of F U),
            G.affinePointMap (CommAlgCat.ofHom U.val) p = a.val ∧
            G.affinePointMap (CommAlgCat.ofHom j) p = J a) ∧
          Injective J ∧
          (∀ x : R, ∀ n : ℕ, 0 < n → IsPeriodicPt s n x → ∃ a, J a = x) ∧
          ∀ ρ : A ≃* A, (∀ a, (ρ a).val = Fr • a.val) → ∀ a, J (ρ a) = s (J a)

end Langlands.Ngo.Counting
