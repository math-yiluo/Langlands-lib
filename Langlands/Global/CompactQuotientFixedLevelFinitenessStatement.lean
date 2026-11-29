import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.AdelicGroupProduct
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Unitary.DiscretePart

/-! # Finitely many irreducible summands of fixed level and archimedean type on a compact `[G]`

Let `G` be a connected reductive group over a number field `F` whose canonical quotient
`[G] = A_G G(F) \ G(𝔸_F)` is compact, `L` an open subgroup of the finite adelic points
`G(𝔸_{F,f})`, and `σ` an irreducible representation of the archimedean points `G(F_∞)` on a
Hilbert space. The proposition `CompactQuotientFixedLevelFinitenessStatement` asserts that in
every orthogonal family of irreducible closed `G(𝔸_F)`-invariant subspaces of `L²([G])`, only
finitely many members contain a nonzero `L`-fixed vector and an isometric
`G(F_∞)`-equivariant copy of `σ`.

This is an analogue, for the canonical quotient of a group with compact `[G]`, of the
fixed-level count of Deligne–Kazhdan–Vignéras 1984, Appendix 2 (printed pp. 108–109), which
works with the full adelic centre and a fixed central character. It rests on the decomposition
of `L²` of the compact quotients of `G(F_∞)` by the arithmetic subgroups of level `K` as discrete
sums of irreducible representations with finite multiplicities; the paired Markdown gives the
argument. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme AdelicGroupPoints

/-- **Finitely many irreducible summands of fixed level and archimedean type** (after
Deligne–Kazhdan–Vignéras 1984, Appendix 2, printed pp. 108–109). Let `F` be a number field and
`G` an affine group scheme over `F`, locally of finite type and connected reductive, whose
canonical quotient `[G] = A_G G(F) \ G(𝔸_F)` is compact. Let `L` be an open subgroup of
`G(𝔸_{F,f})`, `H` a complex Hilbert space and `σ` a representation of `G(F_∞)` on `H` whose only
closed invariant subspaces are `0` and `H ≠ 0`. Let `P` be a family of nonzero closed
`G(𝔸_F)`-invariant subspaces of `L²([G])` (canonical measure, right regular representation)
without closed invariant subspaces other than `0` and themselves, whose inclusions form an
orthogonal family. Then only finitely many members `P i` contain a nonzero vector fixed by the
right translations by the points of `L` and are the target of a linear isometry `H → P i`
intertwining `σ` with the right translations by the points of `G(F_∞)` (each included in
`G(𝔸_F)` with the other component `1`). -/
def CompactQuotientFixedLevelFinitenessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G),
    CompactSpace (CanonicalQuotient F G) →
    ∀ (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H),
      Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ →
    ∀ (I : Type) (P : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      (∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) (P i)) →
      OrthogonalFamily ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ) →
      {i : I | (∃ x ∈ P i, x ≠ 0 ∧ ∀ b ∈ L,
          canonicalL2RightAction F G centralSplitTorusCharacter hG (ofFinite F G b) x = x) ∧
        ∃ f : H →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G),
          (∀ x : H, f x ∈ P i) ∧
          ∀ (g : InfiniteAdelicGroupPoints F G) (x : H),
            f (σ g x) =
              canonicalL2RightAction F G centralSplitTorusCharacter hG (ofInfinite F G g)
                (f x)}.Finite

end Langlands.Global.RestrictionSplitCentre
