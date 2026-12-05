import Langlands.Geometry.Building.QuasiSplitScalarExtensionFamily
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.Admissible.ScalarExtension

/-! # The quasi-split scalar extensions at the identity and over split Galois extensions -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance quasiSplitScalarExtensionComparisonAffine {k ℓ : Type u} [Field k] [Field ℓ]
    [Algebra k ℓ] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

/-- The family `quasiSplitScalarExtensions` of KP §7.9.2 compared with the identity and with
the Galois characterization. Let `G` be quasi-split over a field with a surjective integer
valuation and Henselian valuation ring, with building data `B` and a torus `Z` representing
the centralizer of the maximal split torus, and let `E = quasiSplitScalarExtensions hv hH Z hG`.

1. The member of `E` for `ℓ = k` preserves and reflects specialness.
2. Let `ℓ/k` be finite Galois, `t : T → G` a maximal torus through which the maximal split
   torus factors by `s`, with `T_ℓ` maximal split in `G_ℓ`, and let `B_ℓ` be building data
   of `G_ℓ` on `T_ℓ` for the valuation of `E ℓ`, with apartment class `D`. Transport the
   member `E ℓ` to `B_ℓ` by `buildingComparison` along an identification of its maximal split
   torus with `T_ℓ`. A map `θ : B(G) → B(G_ℓ)` satisfies `IsGaloisScalarExtension` for the
   valuation and ramification index of `E ℓ` exactly when it is this transported member. -/
def QuasiSplitScalarExtensionComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (hG : IsQuasiSplit G)
    (B : IntegerValuationBuildingData v G) (Z : TorusCentralizerTorusData B.i),
    let E := quasiSplitScalarExtensions hv hH Z hG
    (∀ x : B.ReducedBuilding,
      (E k).target.IsSpecialPoint ((E k).embedding x) ↔ B.IsSpecialPoint x) ∧
    ∀ (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [IsGalois k ℓ]
      (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G) (s : B.S ⟶ T),
      CommGroupScheme.groupHom s ≫ t = B.i → IsMaximalTorus t →
      ∀ (hT : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t)),
      haveI : Mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t).hom.hom.left :=
        mono_of_isMaximalSplitTorus hT
      ∀ (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t)
          (IntegerValuation.order (E ℓ).valuation))
        (C : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t))
        (hω : IntegerValuation.IsOmegaCompatible (E ℓ).valuation D C)
        (eS : (E ℓ).target.S ≅ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
        (h : (E ℓ).target.i ≫ (Iso.refl (baseChanged k ℓ G)).hom =
          CommGroupScheme.groupHom eS.hom ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t),
        let Bℓ : IntegerValuationBuildingData (E ℓ).valuation (baseChanged k ℓ G) :=
          ⟨(E ℓ).target.isConnectedReductive, _, _, hT, D, C, hω⟩
        ∀ θ : B.ReducedBuilding → D.ReducedBuilding,
          IsGaloisScalarExtension ℓ (E ℓ).valuation t B s D (E ℓ).ramificationIndex θ ↔
            θ = (E ℓ).target.buildingComparison Bℓ eS (Iso.refl (baseChanged k ℓ G)) h ∘
              (E ℓ).embedding

end Langlands.Geometry.Building
