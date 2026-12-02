import Langlands.Geometry.Building.IntegerValuationBuildingData
import Langlands.Geometry.Building.IntegerValuation
import Langlands.BruhatTits.Cartan.CentralizerValuation

/-!
# Enlarged buildings for an integer-valued valuation (KP §4.3)

For a field `k` with an integer-valued valuation `v` (for instance the maximal unramified
extension `K = F^ur` of a nonarchimedean local field, or a finite extension of `K`) and building
data `B : IntegerValuationBuildingData v G`, this module defines the enlarged building
`B̃(G) = B(G) × V(A_G)` of KP Definition 4.3.2, with `V(A_G)` realized as
`Hom(X^*_k(G), ℝ)`, and its enlarged apartments, translations and point stabilizers.

* `IntegerValuationBuildingData.EnlargedCentral v G`: the real vector space
  `Hom(X^*_k(G), ℝ)`, on which `g ∈ G(k)` acts by `c ↦ c - ω_G(g)`,
  `ω_G(g)(χ) = ord_v(χ(g))` (`realCharacterValuation`).
* `EnlargedBuilding`, `EnlargedApartment`, `enlargedTranslatedApartmentMap`,
  `enlargedStabilizer`, `enlargedTranslation`: as for the building data over a local field in
  `Langlands.Geometry.Building.KPEnlargedBuilding` and `Langlands.Geometry.Building.Admissible.Maps`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Geometry.Building.IntegerValuation

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k]

/-- The central factor `V(A_G) = Hom(X^*_k(G), ℝ)` of the enlarged building for the
integer-valued valuation `v`, as a type carrying the action of `G(k)` by the negative of the
valuation homomorphism. -/
def EnlargedCentral (_v : Valuation k (WithZero (Multiplicative ℤ)))
    (G : GroupScheme (Spec (CommRingCat.of k))) : Type u :=
  rationalCharacters G →+ ℝ

variable (v : Valuation k (WithZero (Multiplicative ℤ)))
  (G : GroupScheme (Spec (CommRingCat.of k)))

instance : AddCommGroup (EnlargedCentral v G) :=
  inferInstanceAs (AddCommGroup (rationalCharacters G →+ ℝ))

instance : Module ℝ (EnlargedCentral v G) :=
  inferInstanceAs (Module ℝ (rationalCharacters G →+ ℝ))

/-- The identification of `EnlargedCentral v G` with `Hom(X^*_k(G), ℝ)`. -/
def EnlargedCentral.equiv : EnlargedCentral v G ≃ₗ[ℝ] (rationalCharacters G →+ ℝ) :=
  LinearEquiv.refl ℝ _

/-- The valuation homomorphism `ω_G : G(k) → V(A_G)`, `ω_G(g)(χ) = ord_v(χ(g))`
(`realCharacterValuation`, corrected KP (2.6.3)). -/
def valuationHom : rationalPoints G →* Multiplicative (EnlargedCentral v G) :=
  realCharacterValuation v G

/-- `g ∈ G(k)` acts on `V(A_G)` by `c ↦ c - ω_G(g)` (KP §4.3, before Definition 4.3.2). -/
instance : MulAction (rationalPoints G) (EnlargedCentral v G) where
  smul g c := c - (valuationHom v G g).toAdd
  one_smul c := by
    change c - (valuationHom v G 1).toAdd = c
    rw [map_one, toAdd_one, sub_zero]
  mul_smul g h c := by
    change c - (valuationHom v G (g * h)).toAdd =
      (c - (valuationHom v G h).toAdd) - (valuationHom v G g).toAdd
    rw [map_mul, toAdd_mul]
    abel

theorem EnlargedCentral.smul_apply (g : rationalPoints G) (c : EnlargedCentral v G)
    (χ : rationalCharacters G) :
    EnlargedCentral.equiv v G (g • c) χ =
      EnlargedCentral.equiv v G c χ - order v (rationalCharacterEval χ g) :=
  rfl

variable {v G} [IsAffineHom G.X.hom] (B : IntegerValuationBuildingData v G)

/-- The enlarged building `B̃(G) = B(G) × V(A_G)` (KP Definition 4.3.2), with the diagonal
action of `G(k)`. -/
abbrev EnlargedBuilding : Type u := B.ReducedBuilding × EnlargedCentral v G

/-- The enlarged base apartment `Ã(S) = A(S) × V(A_G)`. -/
abbrev EnlargedApartment : Type u := B.Apartment × EnlargedCentral v G

/-- The normalizer `N(k)` acts on the enlarged base apartment through its action on `A(S)` and
the action of `G(k)` on `V(A_G)` (KP §4.3.4). -/
instance : MulAction (normalizerPoints B.i) (EnlargedCentral v G) :=
  MulAction.compHom _ (normalizerPoints B.i).subtype

/-- The point `g · x` of `B̃(G)` for `x` in the enlarged base apartment. -/
def enlargedTranslatedApartmentMap (g : rationalPoints G) (x : B.EnlargedApartment) :
    B.EnlargedBuilding :=
  g • ((B.apartmentMap x.1, x.2) : B.EnlargedBuilding)

/-- The full stabilizer of a point of the enlarged building. -/
def enlargedStabilizer (x : B.EnlargedBuilding) : Subgroup (rationalPoints G) :=
  MulAction.stabilizer (rationalPoints G) x

/-- The linear map `V(S) → V(S)/V(S)^Φ × V(A_G)` through which `V(S)` translates the enlarged
apartment (KP §4.3.4). -/
def enlargedTranslation : V B.S →ₗ[ℝ] TranslationSpace B.i × EnlargedCentral v G :=
  LinearMap.prod (rootAnnihilator B.i).mkQ
    ((EnlargedCentral.equiv v G).symm.toLinearMap.comp
      (BruhatTits.Cartan.restrictionEvaluation B.i))

end Langlands.Geometry.Building.IntegerValuationBuildingData
