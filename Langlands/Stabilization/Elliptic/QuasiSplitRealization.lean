import Langlands.Stabilization.Elliptic.DualModel
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Quasi-split groups with a prescribed matrix L-group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme
open Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false

/-- Every matrix L-group over the absolute Galois group of a number field satisfying the
hypotheses recorded in `DualModel` (closed, split by a continuous homomorphic section, with a
Zariski-closed dual group having no nontrivial normal unipotent subgroup) is the L-group of a
quasi-split group: some quasi-split `H` over `F` admits a dual model in it. -/
def QuasiSplitRealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : MatrixLGroup Gal(AlgebraicClosure F/F)),
    IsClosed (L.group : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) →
    (∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n,
      Continuous s ∧ ∀ σ, (s σ, σ) ∈ L.group) →
    L.Algebraic →
    (∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    ∃ H : GroupScheme (Spec (CommRingCat.of F)), IsQuasiSplit H ∧ Nonempty (DualModel F H L)

end Langlands.Stabilization.Elliptic
