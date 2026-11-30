import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilRealizationLifting
import Langlands.Correspondence.Laumon.WeilRealizationCondensedLifting
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Adjunction
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # The derived unit of condensed geometric-fibre descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The derived unit of condensed geometric-fibre descent.** For every finite field `k`, prime
`ℓ ≠ char k` and separated `k`-scheme `X` of finite type, with `Λ = Profinite.padicAlgClRingObj ℓ`:
condensed geometric-fibre descent `J₀ = geometricFiberWeilLowerStar Λ X.hom` has an additive right
adjoint `G` such that the unit `L ⟶ RG (J L)` of the derived adjunction
`J ⊣ RG` (`Adjunction.mapDerivedCategoryRightDerivedAdjunction`, where `J` is the functor
`J₀.mapDerivedCategory` and `RG` the right derived functor `G.rightDerivedFunctor`) is an
isomorphism at every arithmetic bounded constructible complex `L`. -/
def CondensedGeometricFiberDerivedUnitStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
    ∃ (G : Endofunctor.IsoAlgebra
        (lowerStar (Profinite.padicAlgClRingObj ℓ) X.hom.geometricGaloisFrobenius.asIso.inv) ⥤
          CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
            (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
      (_ : G.Additive)
      (adj : geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom ⊣ G),
      ∀ L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        IsIso (adj.mapDerivedCategoryRightDerivedAdjunction.unit.app L.obj)

/-- `CondensedGeometricFiberDerivedUnitStatement` implies full faithfulness of Weil realization,
`WeilRealizationFullyFaithfulStatement`: an invertible unit at `L` makes `J` bijective on morphisms
into `L`. -/
theorem weilRealizationFullyFaithful_of_condensedDerivedUnit
    (h : CondensedGeometricFiberDerivedUnitStatement.{u}) :
    WeilRealizationFullyFaithfulStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  obtain ⟨G, _, adj, hL⟩ := h k ℓ X
  let Λ := Profinite.padicAlgClRingObj ℓ
  let A := (boundedConstructible (condensedRingObj Λ X.left)).ι
  let J := (geometricFiberWeilLowerStar Λ X.hom).mapDerivedCategory
  have hb : ∀ (K L : Dᵇc(X.left)⟦Λ⟧), Function.Bijective ((A ⋙ J).map : (K ⟶ L) → _) := by
    intro K L
    have : IsIso (adj.mapDerivedCategoryRightDerivedAdjunction.unit.app (A.obj L)) := hL L
    exact (adj.mapDerivedCategoryRightDerivedAdjunction.map_bijective_of_isIso_unit_app
      K.obj).comp
        (boundedConstructible (condensedRingObj Λ X.left)).fullyFaithfulι.homEquiv.bijective
  obtain ⟨hAJ⟩ := (Functor.FullyFaithful.nonempty_iff_map_bijective (A ⋙ J)).2 hb
  let hR := weilRealizationFullyFaithfulOfCondensed ℓ X hAJ
  exact ⟨hR.full, hR.faithful⟩

end Langlands.Henniart.Laumon
