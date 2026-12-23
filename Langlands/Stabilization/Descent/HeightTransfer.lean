import Langlands.Stabilization.Descent.SupportHeight
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.CocharacterTransport
import Langlands.Global.AdelicLocalCharacterNorm

/-! # Comparison of character heights through the norm diagram in MW VI.5.3 -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global Global.AdelicGroupPoints GroupScheme Endoscopy.SimultaneousTransfer

universe u

namespace HeightTransfer

variable (F : Type u) [Field F] [NumberField F]

abbrev Line := (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp

/-- The tautological character of the multiplicative group. -/
def taut : rationalCharacters (Line F) := Additive.ofMul (𝟙 (Line F))

variable (G H : GroupScheme (Spec (CommRingCat.of F)))

section Geometric

variable (E : Type u) [Field E] [Algebra F E]

abbrev extend := GroupScheme.baseChange (Spec.algebraMap F E)

/-- Projection of points of the base change to points with coefficients in `E`. -/
def project : rationalPoints ((extend F E).obj G) ≃* G.affinePoints (CommAlgCat.of F E) :=
  baseChangeBasePointsEquiv (Spec.algebraMap F E) G

/-- Evaluate the global character over the geometric field of the diagram. -/
def evaluate (χ : rationalCharacters G) :
    rationalPoints ((extend F E).obj G) →* Eˣ :=
  (characterUnits F G χ.toMul (CommAlgCat.of F E)).comp (project F G E).toMonoidHom

variable (v : Place F) (j : placeCompletion F v ⟶ CommAlgCat.of F E)

def liftPoint (x : PlaceGroupPoints F G v) : rationalPoints ((extend F E).obj G) :=
  (project F G E).symm (G.affinePointMap j x)

def extendUnit : (placeCompletion F v)ˣ →* Eˣ :=
  Units.map j.hom.toRingHom.toMonoidHom

end Geometric

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The geometric norm relation with the character identity on the pinned torus.
The shift of origins is measured by the rational point `c` of the multiplicative group. -/
def Matches (θ : G ≅ G) (β : H ≅ H) (χ : rationalCharacters G) (ψ : rationalCharacters H)
    (c : RationalGroupPoints F (Line F)) (v : Place F)
    (x : PlaceGroupPoints F G v) (y : PlaceGroupPoints F H v) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : IsAlgClosed E)
    (j : placeCompletion F v ⟶ CommAlgCat.of F E), Function.Injective j ∧
    ∃ N : NormChart ((extend F E).mapIso θ) ((extend F E).mapIso β),
      (∀ t, evaluate F G E χ (N.sourceT t) =
        evaluate F H E ψ (N.targetT (N.ξPoints t))) ∧
      evaluate F G E χ N.e = evaluate F H E ψ N.e' *
        extendUnit F E v j (characterUnits F (Line F) (taut F).toMul (placeCompletion F v)
          (atPlace F (Line F) v (rational F (Line F) c))) ∧
      N.Related (liftPoint F H E v j y) (liftPoint F G E v j x)

end HeightTransfer

open HeightTransfer SupportHeight

/-- Height compatibility for matching points in `V` and matching exterior
representatives, allowing a common rational discrepancy of the two origins. -/
def HeightTransferStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left]
    (θ : G ≅ G) (β : H ≅ H) (χ : rationalCharacters G) (ψ : rationalCharacters H),
    characterRestrict θ.hom χ = χ → characterRestrict β.hom ψ = ψ →
    ∀ (V : Finset (Place F))
      (K : ∀ v, Subgroup (PlaceGroupPoints F G v))
      (L : ∀ v, Subgroup (PlaceGroupPoints F H v))
      (ξ x : ∀ v, PlaceGroupPoints F G v) (ζ y : ∀ v, PlaceGroupPoints F H v),
      (∀ v, IsCompact (K v : Set (PlaceGroupPoints F G v))) →
      (∀ v, IsCompact (L v : Set (PlaceGroupPoints F H v))) →
      (∀ᶠ v in cofinite, ξ v ∈ K v) → (∀ᶠ v in cofinite, ζ v ∈ L v) →
      ∀ c : RationalGroupPoints F (Line F),
      (∀ v ∈ V, Matches F G H θ β χ ψ c v (x v) (y v)) →
      (∀ v ∉ V, Matches F G H θ β χ ψ c v (ξ v) (ζ v)) →
      height F G χ V ξ x = height F H ψ V ζ y

end Langlands.Stabilization.Descent
