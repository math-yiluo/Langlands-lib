import Langlands.Endoscopy.Rigid.Global.LocalCanonical
import Langlands.Endoscopy.Rigid.Global.TateCanonical

/-! # Finite localization of the distinguished class

The finite comparison in the proof of Corollary 3.3.8 in Kaletha,
*Global rigid inner forms*, in terms of continuous cochains at a single place.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

/-- At every place the restriction of a distinguished finite class is the
image of the local canonical class under the localization of bands. The
local coefficients are transported back by the chosen embedding. -/
def FiniteLocalComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (hi : i.Admissible ι) (c : LevelCocycle ι i), c.toClass.IsDistinguished hi →
    ∀ (v : Place F) (W : UExtension (Completion v) (AlgebraicClosure (Completion v))),
    W.IsCanonical (placeInvariant v) → ∀ s : LocalSection W,
    ∃ b : Gal(AlgebraicClosure (Completion v)/Completion v) → LevelPoints ι i (AlgebraicClosure F),
      Continuous b ∧ ∀ σ τ,
        c.val (decomp ι v σ, decomp ι v τ) * b (σ * τ) =
          b σ * (decomp ι v σ • b τ) *
            proj ι i _ (geometricLocalization ι v (s.factorSet (σ, τ)))

end Langlands.Endoscopy.Rigid.Global
