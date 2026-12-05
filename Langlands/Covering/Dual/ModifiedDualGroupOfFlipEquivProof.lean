import Langlands.Covering.Dual.CoverDualInstances
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.Covering.Dual.RootPairingEquivFlip

/-! # The dual group of a cover whose modified root datum is the dual datum

If the modified root datum of degree `n` is equivalent to the dual datum `P.flip` by an
equivalence that is the identity on indices, then the dual group of the cover, the pinned split
group `modifiedDualPinning P Q n hn hQ b k` of the dual of the modified datum, is isomorphic as a
pinned group to every pinned split group over `k` whose root datum is equivalent to `P` by an
equivalence matching the simple indices of `b` with those of its base.

The proof flips the given equivalence (`rootPairingEquivFlip`) to an equivalence of the dual of
the modified datum with `P.flip.flip`, which is `P` by definition, composes it with the
identification `modifiedDualPinningEquiv` of the pinning's root datum and with the given
equivalence `g` to `p.rootDatum`, and lifts the composite by the pinned isomorphism theorem
`Langlands.GroupScheme.pinnedIsomorphism`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open Langlands.GroupScheme

namespace Langlands.Covering.Dual

/-- If the modified root datum of degree `n` is equivalent to `P.flip` by an equivalence that is
the identity on indices, then over every field `k` and for every base `b` the dual group of the
cover is isomorphic, as a pinned group, to every pinned split group over `k` whose root datum is
equivalent to `P` by an equivalence matching the simple indices of `b` with those of its base. -/
theorem modifiedDualGroupOfFlipEquiv : ModifiedDualGroupOfFlipEquivStatement.{u} := by
  rintro ι X Y _ _ _ _ P _ Q n hn hQ ⟨f, hf⟩ b k _ H _ p g hg
  let e₁ : RootPairing.Equiv (dualModifiedRootDatum P Q n hn hQ) P := rootPairingEquivFlip f
  let e : RootPairing.Equiv (modifiedDualPinning P Q n hn hQ b k).rootDatum p.rootDatum :=
    g.comp (e₁.comp (modifiedDualPinningEquiv P Q n hn hQ b k))
  have he : ∀ a : ι, e.indexEquiv a = g.indexEquiv a := by
    intro a
    change g.indexEquiv (f.indexEquiv a) = g.indexEquiv a
    rw [hf]
  obtain ⟨F, -⟩ := pinnedIsomorphism k _ H (modifiedDualPinning P Q n hn hQ b k) p e
    (fun a => by rw [he, modifiedDualPinning_simple_iff]; exact hg a)
  exact ⟨F⟩

end Langlands.Covering.Dual
