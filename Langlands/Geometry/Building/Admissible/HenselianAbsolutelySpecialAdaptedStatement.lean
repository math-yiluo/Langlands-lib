import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.QuasiSplitScalarExtensionFamily

/-!
# Adapted pairs with an absolutely special source point (KP Proposition 14.8.4)

Let `K = F^ur` be the maximal unramified extension of a nonarchimedean local field `F` and
`G ⊆ H` connected reductive `K`-groups. `HenselianAbsolutelySpecialAdaptedStatement` is KP
Proposition 14.8.4 with the source point absolutely special for the scalar extensions
`quasiSplitScalarExtensions` of `B(G)`: if `y₁ ∈ B(H_ℓ)` has `G(ℓ)^1_x ⊆ H(ℓ)^1_{y₁}` for a
finite Galois extension `ℓ/K` splitting `G` and `H`, the point `y` of `B(H)` closest to `y₁`
exists, is unique, and `(x, y)` is a pair of adapted points.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

private instance henselianAbsolutelySpecialAdaptedAffine {k ℓ : Type u} [Field k] [Field ℓ]
    [Algebra k ℓ] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

/-- **KP Proposition 14.8.4** over `K = F^ur`, with an absolutely special source point. Let
`F` be a nonarchimedean local field, `K = F^ur` with its normalized valuation `v`,
`f : G ⟶ H` a closed immersion of `K`-groups with building data `B`, `B'` (maximal split tori
`S`, `S'`), `aG : A → G` the split component of `G`, `Z` a torus representing the centralizer
of `S` in `G`, and `t : T → G`, `t' : T' → H` maximal tori with `s : S → T`, `s' : S' → T'`.
Let `ℓ/K` be a finite Galois extension with normalized valuation `vℓ` and ramification index
`e` splitting `T` and `T'`, `D_G`, `D_H` the apartment classes of `T_ℓ`, `T'_ℓ` for `vℓ`, and
`θ_G : B(G) → B(G_ℓ)`, `θ_H : B(H) → B(H_ℓ)` the KP 7.9.2 embeddings
(`IsGaloisScalarExtension`). Let `B_ℓ`, `B'_ℓ` be building data of `G_ℓ`, `H_ℓ` with the split
maximal tori `T_ℓ`, `T'_ℓ` and apartment classes `D_G`, `D_H`, `f_ℓ` the base change of `f`,
and give `B(H_ℓ)` the complete non-positively curved metric with `H_ℓ(ℓ)` acting by isometries
whose restriction to each apartment is the root distance. If `x ∈ B(G)` is absolutely special
for the scalar extensions `quasiSplitScalarExtensions` built from `Z` (`G` is quasi-split over
`K`), and `y₁ ∈ B(H_ℓ)` satisfies `f_ℓ(G(ℓ)_{(θ_G x, c)}) ⊆ H(ℓ)_{(y₁, c')}` for some central
parts `c`, `c'`, then exactly one `y ∈ B(H)` minimizes `dist (θ_H y) y₁`, and for every such
`y` the pair `(x, y)` is adapted for `G` and `H`, with any central parts. -/
def HenselianAbsolutelySpecialAdaptedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
      (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (aG : A.toGrp ⟶ G), IsSplitComponent aG →
    ∀ (Z : TorusCentralizerTorusData B.i),
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
      (s : B.S ⟶ T), IsMaximalTorus t →
    ∀ (T' : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t' : T'.toGrp ⟶ H)
      (s' : B'.S ⟶ T'), IsMaximalTorus t' →
    ∀ (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
      [FiniteDimensional (inertiaFixedField F) ℓ] [IsGalois (inertiaFixedField F) ℓ]
      (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))), Function.Surjective vℓ →
    ∀ e : ℕ, (∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e) →
    ∀ (hT : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
      (hT' : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t')),
      haveI : Mono ((GroupScheme.baseChange
          (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left :=
        mono_of_isMaximalSplitTorus hT
      haveI : Mono ((GroupScheme.baseChange
          (algebraBaseMap (inertiaFixedField F) ℓ)).map t').hom.hom.left :=
        mono_of_isMaximalSplitTorus hT'
      ∀ (DG : KPApartmentData
          (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)
          (IntegerValuation.order vℓ))
        (DH : KPApartmentData
          (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
          ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t')
          (IntegerValuation.order vℓ))
        (θG : B.ReducedBuilding → DG.ReducedBuilding)
        (θH : B'.ReducedBuilding → DH.ReducedBuilding),
        IsGaloisScalarExtension ℓ vℓ t B s DG e θG →
        IsGaloisScalarExtension ℓ vℓ t' B' s' DH e θH →
      ∀ (hGℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ G))
        (CG : CentralizerDatum
          (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t))
        (hωG : IntegerValuation.IsOmegaCompatible vℓ DG CG)
        (hHℓ : IsConnectedReductive (baseChanged (inertiaFixedField F) ℓ H))
        (CH : CentralizerDatum
          (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T')
          ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t'))
        (hωH : IntegerValuation.IsOmegaCompatible vℓ DH CH),
      let Bℓ : IntegerValuationBuildingData vℓ (baseChanged (inertiaFixedField F) ℓ G) :=
        ⟨hGℓ, _, _, hT, DG, CG, hωG⟩
      let B'ℓ : IntegerValuationBuildingData vℓ (baseChanged (inertiaFixedField F) ℓ H) :=
        ⟨hHℓ, _, _, hT', DH, CH, hωH⟩
      ∀ [MetricSpace DH.ReducedBuilding] [CompleteSpace DH.ReducedBuilding]
        [IsIsometricSMul (rationalPoints (baseChanged (inertiaFixedField F) ℓ H))
          DH.ReducedBuilding],
        Langlands.Geometry.Metric.KP.IsNonpositivelyCurved DH.ReducedBuilding →
        DH.IsRootDistanceMetric inferInstance →
      ∀ (x : B.ReducedBuilding) (y₁ : DH.ReducedBuilding),
        IsAbsolutelySpecial
          (quasiSplitScalarExtensions (MaximalUnramified.valuation_surjective F)
            (MaximalUnramified.valuationSubring_isHenselian F) Z
            (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)) x →
        (∃ (c : EnlargedCentral vℓ (baseChanged (inertiaFixedField F) ℓ G))
            (c' : EnlargedCentral vℓ (baseChanged (inertiaFixedField F) ℓ H)),
          Bℓ.enlargedStabilizer (θG x, c) ≤
            (B'ℓ.enlargedStabilizer (y₁, c')).comap (rationalPoints.map
              ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map f))) →
          (∃! y : B'.ReducedBuilding,
            ∀ y' : B'.ReducedBuilding, dist (θH y) y₁ ≤ dist (θH y') y₁) ∧
          ∀ y : B'.ReducedBuilding,
            (∀ y' : B'.ReducedBuilding, dist (θH y) y₁ ≤ dist (θH y') y₁) →
            ∀ (c : EnlargedCentral (MaximalUnramified.valuation F) G)
              (c' : EnlargedCentral (MaximalUnramified.valuation F) H),
              IsAdaptedPair B B' f aG (x, c) (y, c')

end Langlands.Geometry.Building
