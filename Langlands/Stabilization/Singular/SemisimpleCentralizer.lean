import Langlands.Stabilization.Singular.AdelicCentralizerSign
import Langlands.Stabilization.Singular.SemisimpleObstruction

/-! # The centralizers in an adelic geometric class -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open NumberField Geometric.Descent Global Elliptic
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- The full centralizer of any evaluation of a member of the geometric
class becomes isomorphic to the reference centralizer. Consequently the
centralizer is connected reductive, and the torus case has local sign one. -/
def SemisimpleCentralizerStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G),
    (∀ x : rationalPoints G, ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) =
      r.geometricClass → IsConnectedReductive (fullCentralizer r.hG x).group ∧
      ∀ a : AdelicGroupPoints F G, IsConj (extendSection F G (Adeles F) x) a →
        HasAdelicCentralizerSign r.hG a 1) ∧
    ∀ a : AdelicGroupPoints F G, r.InClass a →
      (∀ (K : Type) [Field K] [Algebra F K] [CharZero K] (p : Adeles F →ₐ[F] K),
        let h := connectedReductiveFieldExtensionStatement F K G r.hG
        let C := (fullCentralizer h (adelicSection G p a)).group
        Nonempty (baseChanged F (AlgebraicClosure K) r.H ≅ baseChanged K (AlgebraicClosure K) C) ∧
        IsConnectedReductive C ∧ (IsTorus r.H → IsTorus C ∧ signAt r.hG a p = 1)) ∧
      (∀ b : AdelicGroupPoints F G, IsConj a b → ∀ ε : ℤˣ,
        HasAdelicCentralizerSign r.hG b ε ↔ HasAdelicCentralizerSign r.hG a ε) ∧
      (IsTorus r.H → HasAdelicCentralizerSign r.hG a 1)

end Langlands.Stabilization.Singular
