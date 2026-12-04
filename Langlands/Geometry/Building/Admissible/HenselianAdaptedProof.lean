import Langlands.Geometry.Building.Admissible.ClosestPointProof
import Langlands.Geometry.Building.Admissible.HenselianAdaptedStatement
import Langlands.Geometry.Building.Admissible.SplitAdaptedProof
import Langlands.Geometry.Building.Admissible.StabilizerTorusProof
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.SplitCentralEmbedding
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Adapted pairs over the maximal unramified extension (KP Proposition 14.8.4) -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

private instance baseChangedAffine {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

private theorem splitAdapted_of_stabilizer_le
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (v : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (e : ℕ) (he : ∀ a : inertiaFixedField F,
      v (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e)
    (G H : GroupScheme (Spec (CommRingCat.of ℓ))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : G ⟶ H) (hf : IsClosedSubgroup f)
    (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (hG : IsMaximalTorus B.i) (hH : IsMaximalTorus B'.i)
    (A : CommGroupScheme (Spec (CommRingCat.of ℓ))) (aG : A.toGrp ⟶ G)
    (haG : IsSplitComponent aG) (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding)
    (hx : B.apartment.IsSpecialBuildingPoint x.1)
    (hxy : B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f)) :
    IsAdaptedPair B B' f aG x y := by
  obtain ⟨g, x₀, hg⟩ := B.exists_smul_apartmentMap x.1
  let z : B.EnlargedApartment := (x₀, g⁻¹ • x.2)
  have hxChart : B.enlargedTranslatedApartmentMap g z = x :=
    Prod.ext hg (smul_inv_smul g x.2)
  obtain ⟨h, φ, y₀, hφ, hy⟩ :=
    stabilizerTorus F ℓ v hv e he G H f hf B B' x y hxy g z hxChart
  refine (splitAdapted F ℓ v hv e he G H f hf B B' hG hH A aG haG).1 x y hx ?_ hxy
  obtain ⟨j, hj, -, -⟩ := haG.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  refine ⟨h, j ≫ φ, ?_, y₀, hy⟩
  calc
    aG ≫ f = CommGroupScheme.groupHom j ≫ B.i ≫ (G.innerIso g).hom ≫ f := by
      rw [← Category.assoc (CommGroupScheme.groupHom j) B.i, hj, ← Category.assoc,
        haG.isCentralSplitTorus.isCentral.comp_innerIso_hom]
    _ = _ := by
      rw [show B.i ≫ (G.innerIso g).hom ≫ f =
        CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom from hφ]
      change _ = (CommGroupScheme.groupHom j ≫ CommGroupScheme.groupHom φ) ≫ _
      simp only [Category.assoc]

/-- **KP Proposition 14.8.4** over `K = F^ur`, for a point special over `K` whose image is
special over the splitting field: the closest reduced point exists uniquely and gives
adapted pairs for all central coordinates. -/
theorem henselianAdapted : HenselianAdaptedStatement.{u} := by
  have hclosest : ClosestPointAdaptedStatement.{u} := closestPointAdapted
  unfold ClosestPointAdaptedStatement at hclosest
  intro F fieldF valuativeRelF topologyF localFieldF G H affineG affineH f hf B B' A aG haG
    T t s ht T' t' s' ht' ℓ fieldℓ algebraℓ finiteℓ galoisℓ vℓ hvℓ e he hT hT' DG DH θG θH
    hθG hθH hGℓ CG hωG hHℓ CH hωH Bℓ B'ℓ metric complete isometric hNPC hDist x y₁ hx hxℓ hStab
  let fℓ : baseChanged (inertiaFixedField F) ℓ G ⟶ baseChanged (inertiaFixedField F) ℓ H :=
    (GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map f
  have hfℓ : IsClosedSubgroup fℓ := hf.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)
  have hGmax : IsMaximalTorus Bℓ.i :=
    (@maximalTorusBaseChange (inertiaFixedField F) ℓ _ _ _ G
      B.isConnectedReductive.smooth _ T t ht.1 ht.2.1).mp ht
  have hHmax : IsMaximalTorus B'ℓ.i :=
    (@maximalTorusBaseChange (inertiaFixedField F) ℓ _ _ _ H
      B'.isConnectedReductive.smooth _ T' t' ht'.1 ht'.2.1).mp ht'
  obtain ⟨Aℓ, aGℓ, haGℓ⟩ := (splitComponentStatement ℓ (baseChanged (inertiaFixedField F) ℓ G) hGℓ).1
  obtain ⟨c, c', hStab⟩ := hStab
  let xℓ : Bℓ.EnlargedBuilding := (θG x, c)
  let yℓ : B'ℓ.EnlargedBuilding := (y₁, c')
  have hNested :
      Bℓ.enlargedStabilizer xℓ ≤ (B'ℓ.enlargedStabilizer yℓ).comap (rationalPoints.map fℓ) :=
    hStab
  have adapt := @splitAdapted_of_stabilizer_le F _ _ _ _ ℓ _ _ _ vℓ hvℓ e he
    (baseChanged (inertiaFixedField F) ℓ G) (baseChanged (inertiaFixedField F) ℓ H)
    (baseChangedAffine (G := G) (ℓ := ℓ)) (baseChangedAffine (G := H) (ℓ := ℓ))
    fℓ hfℓ Bℓ B'ℓ
  have had := adapt hGmax hHmax Aℓ aGℓ haGℓ xℓ yℓ hxℓ
    (by with_reducible_and_instances exact hNested)
  with_reducible_and_instances
    refine @hclosest F fieldF valuativeRelF topologyF localFieldF G H affineG affineH f hf B B' A aG haG
      T t s ht T' t' s' ht' ℓ fieldℓ algebraℓ finiteℓ galoisℓ vℓ hvℓ e he hT hT'
      DG DH θG θH hθG hθH hGℓ CG hωG hHℓ CH hωH Aℓ aGℓ haGℓ
      metric complete isometric hNPC hDist x y₁ hx ?_
  refine ⟨c, c', ?_⟩
  with_reducible_and_instances exact had

end Langlands.Geometry.Building
