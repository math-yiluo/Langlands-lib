import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.Covering.KazhdanPatterson.TypeASteinberg

/-!
# Matsumoto's kernel of the rank-one Steinberg group

Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés* (1969), §5,
Corollary 5.11 for `G = SL₂`, which is of symplectic type: the kernel of the projection of
Steinberg's group (relations (A) and (B′)) onto `SL(2, F)` is central and isomorphic to the
abelian group `S(F)` on symbols `c(a, b)` with the relations (S1)–(S3), the symbol `c(a, b)`
corresponding to the torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` at the simple root `α`. Matsumoto
assumes the field infinite; this file states the proposition over every field and does not
prove it.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KazhdanPatterson

universe u

/-- For every field `F`, the kernel of the projection of the rank-one type A Steinberg group
(generators `x_α(t)` and `x_{-α}(t)` for `α = (0, 1)` and `-α = (1, 0)` on `Fin 2`, relations
(A) and (B′)) onto `SL(2, F)` is central, and one multiplicative equivalence from Matsumoto's
symplectic symbol group `S(F)` onto that kernel sends each symbol `c(a, b)` to the torus defect
`h_α(a) h_α(b) h_α(ab)⁻¹` at the simple root `α = (0, 1)`. -/
def TypeARankOneMatsumotoKernelStatement : Prop :=
  ∀ (F : Type u) [Field F],
    SteinbergGroup.HasMatsumotoKernel (typeASteinbergProjection 1 F)
      (Set.range (TypeARoot.simple (m := 1))) (SymplecticSteinbergK2.symbol (F := F))

end Langlands.Covering.BrylinskiDeligne
