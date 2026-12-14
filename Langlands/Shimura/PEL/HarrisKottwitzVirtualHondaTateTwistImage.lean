import Langlands.AbelianScheme.VirtualFrobeniusPower

/-! # Restriction of a virtual twist to a stable image -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme

namespace Langlands.Shimura.PEL.KottwitzPointCount

local notation "loc" p:max a:max => CoefficientExtension.of (R := PrimeLocalIntegers p) a

/-- The arithmetic twist restricts to the image of an actual endomorphism
commuting rationally with virtual Frobenius. -/
def VirtualTwistImageStatement (p r : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (φ : Spec (.of k) ⟶ Spec (.of k)) (hc : (p : Γ(Spec (.of k), ⊤)) = 0)
    (hφ : φ = (Spec (.of k)).iterateFrobenius Fact.out hc r)
    {A B : AbelianScheme (Spec (.of k))} (q : A ⟶ B) (j : B ⟶ A)
    (e : loc p ((baseChange φ).obj A) ≅ loc p A) : Prop :=
  Surjective (hom q) → IsClosedImmersion (hom j) →
  Commute (endPToEnd0 p A (virtualFrobeniusP φ hc r hφ e))
    (endToEnd0 A (End.of (q ≫ j))) →
  ∃ w : loc p ((baseChange φ).obj B) ≅ loc p B,
    compP p B B A (virtualFrobeniusP φ hc r hφ w).asHom (homToHomP p j) =
      compP p B A A (homToHomP p j) (virtualFrobeniusP φ hc r hφ e).asHom

end Langlands.Shimura.PEL.KottwitzPointCount
