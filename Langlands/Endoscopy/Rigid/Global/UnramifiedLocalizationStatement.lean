import Langlands.Endoscopy.Rigid.Global.UnramifiedCocycle
import Langlands.Endoscopy.Rigid.Global.CanonicalGerbe
import Langlands.GroupScheme.Reductive.Basic

/-! # Unramifiedness of localized rigid cocycles

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, Proposition 3.9.1.
-/

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open NumberField IsDedekindDomain
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

/-- For the canonical class, a global rigid cocycle localizes at almost every
finite place to an inflation from integral unramified cocycles, modulo only
the coboundaries in the given finite central subgroup. -/
def UnramifiedLocalizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (B : Tower F), B.Admissible ιF → ∀ ξ : BandH2 ιF, ξ.IsCanonical B →
    ∀ E : PExtension ιF, E.Represents ξ →
    ∀ W : LocalExtensions F, W.IsCanonical → ∀ (L : ∀ v, LocalizingMap v E (W v))
      (Z G : GroupScheme (Spec (CommRingCat.of F))) (i : Z ⟶ G),
      IsConnectedReductive G → Mono i.hom.hom → IsCentral i → IsFinite Z.X.hom →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
        (M : IntegralModel ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) F G),
        IsReductive M.group →
        ∀ z : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) i),
          ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ w ∉ T, ∃ hw : w ∉ S,
            localizationModCenter (L (.inr w)) (schemeCoefficientMap ιF (.inr w) i) z ∈
              Set.range (unramifiedInflation w i M hw (W (.inr w)))

end Langlands.Endoscopy.Rigid.Global
