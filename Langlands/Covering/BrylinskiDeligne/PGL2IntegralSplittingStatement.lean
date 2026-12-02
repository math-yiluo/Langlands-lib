import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Covering.BrylinskiDeligne.PGL2ScalarGraph
import Langlands.KTheory.HilbertNormResiduePairing

/-!
# Splitting of the quadratic scalar graph cover of PGL₂ over PGL₂(𝒪)

For a nonarchimedean local field `F` whose residue field has odd characteristic and
a unit `η` of `F`, the quotient
`(GL₂(F) × μ₂(F)) / {(zI, (η, z)₂) : z ∈ Fˣ}` of Gan and Gao, *The Langlands–Weissman
program for Brylinski–Deligne extensions* (Astérisque 398, 2018), §4.6, is the group
`PGL2ScalarGraph.Extension (hilbertNormResiduePairing hζ η)`, a central extension of
`PGL₂(F)` by `μ₂(F)`. `PGL2IntegralSplittingStatement` states that this extension
splits over `PGL₂(𝒪[F])`, that is, the map `PGL₂(𝒪[F]) → PGL₂(F)` lifts to a group
homomorphism into the extension, exactly when the normalized order of `η` is even,
equivalently when `η ∈ 𝒪[F]ˣ Fˣ²` (Gan–Gao, introduction, p. 191, and §4.6,
pp. 211–212). This file states the proposition and does not prove it.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.ClassFieldTheory.Local Langlands.KTheory ValuativeRel

universe u

/-- For a nonarchimedean local field `F` with `2 ≠ 0` in its residue field, a witness
`hζ` of a primitive square root of unity in `F` and a unit `η`, the quotient of
`GL₂(F) × μ₂(F)` by the pairs `(zI, (η, z)₂)` admits a group homomorphism from
`PGL₂(𝒪[F])` lifting the map induced by `𝒪[F] → F` if and only if the normalized
order of `η` is even. -/
def PGL2IntegralSplittingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (_h2 : (2 : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots 2 F).Nonempty) (η : Fˣ),
    (∃ s : Matrix.ProjGenLinGroup (Fin 2) 𝒪[F] →*
        PGL2ScalarGraph.Extension (hilbertNormResiduePairing hζ η),
      (PGL2ScalarGraph.projection (hilbertNormResiduePairing hζ η)).comp s =
        Matrix.ProjGenLinGroup.map (algebraMap 𝒪[F] F)) ↔
      Even (normalizedUnitOrder F (.ofMul η))

end Langlands.Covering.BrylinskiDeligne
