import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.CohomologySheafConstructible

/-!
# Geometric stalks at geometric points over the same point

Let `X` be a scheme, `x ∈ X` a point and `H` an `l`-adic sheaf on `X` whose pullback to
`Spec κ(x)` along `X.fromSpecResidueField x` is lisse. Then the geometric stalks of `H` at any
two geometric points `Spec Ω → X`, `Spec Ω' → X` with image `x` have the same dimension: both
points factor through `Spec κ(x) → X`, and a lisse sheaf on the spectrum of a field (an
irreducible scheme) has geometric stalks of the same dimension at all geometric points.

For the cohomology sheaves `𝓗ⁱK = curveCohomologySheaf ℓ X K i` of a bounded constructible
complex `K` on a scheme with noetherian underlying space, the pullback to the spectrum of every
field is lisse (`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`), so the
hypothesis always holds.

## Main results

- `exists_specMap_comp_fromSpecResidueField`: a morphism `Spec K ⟶ X` from the spectrum of a
  field with image `x` factors as `Spec K ⟶ Spec κ(x) ⟶ X` (Mathlib's
  `Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField`).
- `finrank_geometricStalkFunctor_eq_of_base_eq`: the statement above for a sheaf `H` whose
  pullback to `Spec κ(x)` is lisse.
- `finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq`: the case of the
  cohomology sheaves of a bounded constructible complex on a scheme with noetherian underlying
  space.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- A point `s : Spec K ⟶ X` with values in a field factors through the spectrum of the residue
field at its image point `x`. -/
theorem exists_specMap_comp_fromSpecResidueField {K : Type u} [Field K] {X : Scheme.{u}} {x : X}
    (s : Spec (.of K) ⟶ X) (hs : s.base (IsLocalRing.closedPoint K) = x) :
    ∃ a : X.residueField x ⟶ .of K, Spec.map a ≫ X.fromSpecResidueField x = s := by
  subst hs
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X s⟩

variable {l : ℕ} [Fact l.Prime]

/-- Let `H` be an `l`-adic sheaf on `X` whose pullback to `Spec κ(x)` is lisse. The geometric
stalks of `H` at two geometric points of `X` with image `x` have the same dimension. -/
theorem finrank_geometricStalkFunctor_eq_of_base_eq {X : Scheme.{u}} {x : X} {H : AdicSheaf l X}
    (hH : IsAdicLisseSheaf ((X.fromSpecResidueField x)^*ᵃ[l].obj H))
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
    (hs : s.base (IsLocalRing.closedPoint K) = x)
    {K' : Type u} [Field K'] [IsAlgClosed K'] (s' : Spec (.of K') ⟶ X)
    (hs' : s'.base (IsLocalRing.closedPoint K') = x) :
    Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l s).obj H)) =
      Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l s').obj H)) := by
  obtain ⟨a, rfl⟩ := exists_specMap_comp_fromSpecResidueField s hs
  obtain ⟨a', rfl⟩ := exists_specMap_comp_fromSpecResidueField s' hs'
  rw [finrank_geometricStalkFunctor_comp, finrank_geometricStalkFunctor_comp]
  exact hH.finrank_geometricStalkFunctor_eq _ _

/-- Let `K` be a bounded constructible complex on a scheme `X` with noetherian underlying space.
The geometric stalks of the cohomology sheaf `𝓗ⁱK` at two geometric points of `X` with the same
image have the same dimension. -/
theorem finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq (ℓ : ℕ) [Fact ℓ.Prime]
    {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) {x : X}
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : s.base (IsLocalRing.closedPoint Ω) = x)
    {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω'] (s' : Spec (.of Ω') ⟶ X)
    (hs' : s'.base (IsLocalRing.closedPoint Ω') = x) :
    Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ s).obj (curveCohomologySheaf ℓ X K i))) =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ s').obj (curveCohomologySheaf ℓ X K i))) :=
  finrank_geometricStalkFunctor_eq_of_base_eq
    (isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ (F := X.residueField x)
      (X.fromSpecResidueField x) K i) s hs s' hs'

end Langlands.Henniart.Laumon
