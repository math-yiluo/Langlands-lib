import Langlands.Ngo.Counting.GeometricCompact
import WeilConjectures.TraceFormula.BaseChange.LowerShriek
import WeilConjectures.ZetaFunction.TraceFormula

/-! # Model Frobenius and the constant Weil sheaf -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting

universe u

/-- Pullback by the base change of the model's `q`-power Frobenius. -/
def compactFrobenius (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (i : ℤ) : Module.End (PadicAlgCl ℓ)
      (compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i) :=
  compactMap ℓ i (baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom)

/-- The geometric Frobenius action on compactly supported cohomology of the
constant Weil sheaf agrees with model Frobenius pullback, degree by degree. -/
def CompactFrobeniusStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (i : ℤ),
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    letI : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
    let H := (WeilSheaf.adicConstant k ℓ X.left).compactlySupportedCohomology i
    ∃ e : compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i ≃ₗ[PadicAlgCl ℓ]
      H.carrier, ∀ v, e (compactFrobenius ℓ X i v) = H.frobeniusEnd (e v)

end Langlands.Ngo.Counting
