import Langlands.Endoscopy.Rigid.Global.Admissible
import Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceStatement

/-! # Local vanishing for the global rigid band

Kaletha, *Global rigid inner forms*, Proposition 3.4.5, expressed in the
coordinates used for localization of rigid cocycles.
-/

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

/-- Under the change to local geometric points, the decomposition action acts
on both the value of a character and its argument. -/
theorem extendBand_smul_eval {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {v : Place F} {i : Index F}
    (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (p : P ι (AlgebraicClosure F)) (φ : M ι i) :
    (proj ι i _ (extendBand ι v (decomp ι v σ • p))).eval φ =
      Units.map (σ : AlgebraicClosure (Completion v) →* AlgebraicClosure (Completion v))
        ((proj ι i _ (extendBand ι v p)).eval ((decomp ι v σ)⁻¹ • φ)) :=
  Units.ext (decompositionHom_apply (embedding ι v) σ
    ((proj ι i _ p).eval ((decomp ι v σ)⁻¹ • φ) : AlgebraicClosure F))

/-- Every continuous local crossed homomorphism into the global rigid band is
principal for a system of lifts admitting an exhaustive admissible tower. -/
def LocalVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (T : Tower F), T.Admissible ι → ∀ v : Place F, LocalBandH1Vanishes ι v

end Langlands.Endoscopy.Rigid.Global
