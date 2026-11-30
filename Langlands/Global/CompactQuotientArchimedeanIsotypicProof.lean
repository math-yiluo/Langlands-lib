import Langlands.Global.CompactQuotientArchimedeanIsotypicStatement
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Proof that an irreducible summand of `L²([G])` is isotypic at the archimedean place

The theorem `RestrictionSplitCentre.compactQuotientArchimedeanIsotypic` proves
`RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement`. It applies the comparison
`Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute` to the norm-preserving right
regular representation of `G(𝔸_F) = G(F_∞) × G(𝔸_{F,f})` on `L²([G])`, with the commuting
inclusions of the archimedean and finite adelic points. See
`CompactQuotientArchimedeanIsotypicProof.md`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme AdelicGroupPoints

/-- Every adelic point is the product of its archimedean and finite components, included in
`G(𝔸_F)`. -/
theorem exists_ofInfinite_mul_ofFinite (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (g : AdelicGroupPoints F G) :
    ∃ (h : InfiniteAdelicGroupPoints F G) (k : FiniteAdelicGroupPoints F G),
      g = (ofInfinite F G).toMonoidHom h * (ofFinite F G).toMonoidHom k := by
  refine ⟨infinite F G g, finite F G g, ?_⟩
  change g = ofInfinite F G (infinite F G g) * ofFinite F G (finite F G g)
  rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]

/-- **An irreducible summand of `L²([G])` is isotypic at the archimedean place.** -/
theorem compactQuotientArchimedeanIsotypic : CompactQuotientArchimedeanIsotypicStatement := by
  intro F _ _ G _ _ hG _ T₀ W₁ W₂ hT₀ hW₁ hW₂ h₁ h₂
  exact Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute
    (canonicalL2RightAction F G centralSplitTorusCharacter hG)
    (norm_canonicalL2RightAction hG) hT₀
    (ofInfinite F G).toMonoidHom (ofFinite F G).toMonoidHom
    (fun h k => (factors_commute F G h k).eq) (exists_ofInfinite_mul_ofFinite F G) hW₁ hW₂ h₁ h₂

end Langlands.Global.RestrictionSplitCentre
