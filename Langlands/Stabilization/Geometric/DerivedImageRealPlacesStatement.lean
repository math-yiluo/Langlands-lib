import Langlands.Stabilization.Geometric.LocalProduct

/-! # Real detection of the image of derived-group cohomology -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric

/-- Over a number field the real places detect equality in `H¹(F,G)` of classes
coming from the simply connected derived subgroup. -/
def DerivedImageRealPlacesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ G),
    IsConnectedReductive G → IsDerivedSubgroup d → IsSimplyConnected D →
    ∀ (p q : Field.absoluteGaloisGroup F → (barSpec F ⟶ D.X)),
      IsLocallyConstant p → IsLocallyConstant q →
      (∀ σ τ, p (σ * τ) = p σ * (galArrow σ ≫ p τ)) →
      (∀ σ τ, q (σ * τ) = q σ * (galArrow σ ≫ q τ)) →
      ∀ (c : ∀ w : NumberField.InfinitePlace F, w.IsReal → ClosureMap F (AtPlace F (.inl w))),
        let P := fun σ => p σ ≫ d.hom.hom
        let Q := fun σ => q σ ≫ d.hom.hom
        (∀ (w : NumberField.InfinitePlace F) (hw : w.IsReal),
          let K := AtPlace F (.inl w)
          let R := Over.map (algebraBaseMap F K)
          ∃ x : R.obj (barSpec K) ⟶ G.X, ∀ σ : Field.absoluteGaloisGroup K,
            (c w hw).embed ≫ Q ((c w hw).res σ) =
              x * ((c w hw).embed ≫ P ((c w hw).res σ)) * (R.map (galArrow σ) ≫ x)⁻¹) →
        ∃ y : barSpec F ⟶ G.X, ∀ τ : Field.absoluteGaloisGroup F,
          Q τ = y * P τ * (galArrow τ ≫ y)⁻¹

end Langlands.Stabilization.Geometric
