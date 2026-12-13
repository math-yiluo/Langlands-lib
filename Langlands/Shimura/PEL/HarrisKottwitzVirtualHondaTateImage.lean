import Langlands.AbelianScheme.PrimeToP

/-! # Restriction of a prime-local unit to a stable image -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A prime-local automorphism commuting rationally with an integral
endomorphism restricts to a prime-local automorphism of its image. -/
def VirtualStableImageStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    {A B : AbelianScheme (Spec (.of k))} (q : A ⟶ B) (j : B ⟶ A) (u : (EndP p A)ˣ) : Prop :=
  Surjective (hom q) → IsClosedImmersion (hom j) →
  Commute (endPToEnd0 p A u) (endToEnd0 A (CategoryTheory.End.of (q ≫ j))) →
  ∃ w : (EndP p B)ˣ, comp0 B B A (endPToEnd0 p B w).asHom (homToHom0 j) =
    comp0 B A A (homToHom0 j) (endPToEnd0 p A u).asHom

end Langlands.Shimura.PEL.KottwitzPointCount
