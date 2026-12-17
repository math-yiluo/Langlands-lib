import Langlands.Geometry.Perverse.ImmersionSupport
import Langlands.Geometry.Perverse.MiddleTruncationProof
import Langlands.Geometry.Perverse.TStructureProof
import WeilConjectures.WeilSheaf.SmoothPurityUnitBaseChangeGeometricFiber

/-! # Perverse truncation and cohomology over an algebraic closure -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Pullback to the geometric fibre commutes naturally with both perverse truncations,
including their structural arrows, and with the underlying complexes of perverse cohomology. -/
def GeometricTruncationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let Y := geometricFiberOver X
    let P := pull ℓ X.hom.geometricFiberProj
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let h' := hasMiddleCut (AlgebraicClosure k)
      (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom 0
    let t := middleTStructure ℓ X.left h
    let s := middleTStructure ℓ Y.left h'
    ∀ n : ℤ,
      (∃ e : t.truncLE n ⋙ P ≅ P ⋙ s.truncLE n, ∀ K,
        e.hom.app K ≫ (s.truncLEι n).app (P.obj K) = P.map ((t.truncLEι n).app K)) ∧
      (∃ e : t.truncGE n ⋙ P ≅ P ⋙ s.truncGE n, ∀ K,
        P.map ((t.truncGEπ n).app K) ≫ e.hom.app K = (s.truncGEπ n).app (P.obj K)) ∧
      Nonempty (perverseCohomology ℓ X.left h n ⋙ (heart ℓ X.left).ι ⋙ P ≅
        P ⋙ perverseCohomology ℓ Y.left h' n ⋙ (heart ℓ Y.left).ι)

end Langlands.Geometry.Perverse
