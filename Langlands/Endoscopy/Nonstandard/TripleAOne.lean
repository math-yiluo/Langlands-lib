import Langlands.Endoscopy.Nonstandard.TripleClasses
import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOne
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.SpecialLinearBinarySymplectic

/-! # The rank-one nonstandard correspondence in the common SL₂ model -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted LocalDuality
open scoped _root_.CategoryTheory.MonObj

/-- In the split simply connected rank-one model the terminal coroot rule
becomes doubling. It doubles the full rational loci of stable classes. -/
def TripleAOneStatement : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K],
    ∃ (A : DiagramPinned F K) (T : Triple A A),
      A.group = SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F) ∧
      Nonempty (SymplecticMatrix.groupScheme (Fin 1) (CommRingCat.of F) ≅ A.group) ∧
      T.j = Isogeny.homothety A.datum (Units.mk0 2 (by norm_num)) ∧
      T.τ = Equiv.refl _ ∧ (∀ i, T.b i = 2) ∧
      (∀ X, T.toLeviTriple.lieMap X = (2 : K) • X) ∧
      (∀ Y Z, T.toLeviTriple.Corresponds Y Z ↔
        ∃ C : RegularStableClass A, Y ∈ C.val ∧ Z ∈ (fun V => (2 : F) • V) '' C.val) ∧
      ∃ e : RegularStableClass A ≃ RegularStableClass A, ∀ C,
        (e C).val = (fun V => (2 : F) • V) '' C.val

end Langlands.Endoscopy.Nonstandard
