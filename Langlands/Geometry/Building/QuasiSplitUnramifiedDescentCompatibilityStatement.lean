import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.Geometry.Building.UnramifiedScalarExtension
import Langlands.Geometry.Building.IntegerValuationBuildingComparison

/-! # Unramified descent of the quasi-split scalar extension -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

-- Retain the source hypotheses that only constrain the statement.
set_option linter.unusedVariables false in
/-- KP §7.11, opening paragraph, for a quasi-split group: the embedding
`B(G) → B(G_ℓ)` of §7.9.2 is compatible with the embedding `B(G_K) → B(G_L)` of §7.9.2
through unramified descent. Here `K/k` and `L/ℓ` are Galois extensions with `ℓ ⊆ L` and
`K ⊆ L` on which the integer-normalized valuations restrict to the integer-normalized
valuations (index one; in the source, maximal unramified extensions), `dK` and `dL` embed
`B(G)` and `B(G_ℓ)` into `B(G_K)` and `B(G_L)`, and on apartments they are affine with the
natural linear part and land in the Galois-fixed points. The upper map is the §7.9.2
embedding of the quasi-split group `G_K` for the extension `L/K`, made with any `K`-pinning
`PK`, followed by the identification `G_K ×_K L ≅ G_ℓ ×_ℓ L` and the comparison of building
data. The conclusion is the commuting square `dL ∘ θ = U ∘ dK`. -/
def QuasiSplitUnramifiedDescentCompatibilityStatement : Prop :=
  ∀ (k ℓ K L : Type u) [Field k] [Field ℓ] [Field K] [Field L]
    [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ L] [Algebra K L]
    [IsScalarTower k ℓ L] [IsScalarTower k K L]
    [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [IsGalois k K] [IsGalois ℓ L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (K₀ : Type u) [Field K₀] [Algebra k K₀] [Algebra ℓ K₀] [IsScalarTower k ℓ K₀]
    [FiniteDimensional k K₀] [IsGalois k K₀] [FiniteDimensional ℓ K₀] [IsGalois ℓ K₀]
    (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra L K₁] [IsScalarTower K L K₁]
    [FiniteDimensional K K₁] [IsGalois K K₁] [FiniteDimensional L K₁] [IsGalois L K₁]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    [IsAffineHom (baseChanged k K G).X.hom] [Smooth (baseChanged k K G).X.hom]
    [LocallyOfFiniteType (baseChanged k K G).X.hom]
    [IsAffineHom (baseChanged K L (baseChanged k K G)).X.hom]
    [IsAffineHom (baseChanged ℓ L (baseChanged k ℓ G)).X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    (vK : Valuation K (WithZero (Multiplicative ℤ))) (hvK : Function.Surjective vK)
    (hHK : HenselianLocalRing vK.valuationSubring)
    (hKk : vK.comap (algebraMap k K) = v)
    (hLℓ : (henselianExtensionValuation hvK hHK L).comap (algebraMap ℓ L) =
      henselianExtensionValuation hv hH ℓ)
    -- the direct extension over `k`
    (B : IntegerValuationBuildingData v G) (P : GaloisCompatiblePinningData k K₀ G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion)
    (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ)
      (baseChanged k ℓ G))
    (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
    (ha : IsLargestSplitSubtorus a)
    (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)
    -- the unramified descent embeddings
    (BK : IntegerValuationBuildingData vK (baseChanged k K G))
    (CL : IntegerValuationBuildingData (henselianExtensionValuation hvK hHK L)
      (baseChanged ℓ L (baseChanged k ℓ G)))
    (dK : UnramifiedBuildingFixedLocus B BK) (dL : UnramifiedBuildingFixedLocus C CL)
    -- `dK` on the apartment of `B.S`
    (aK : BK.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus).toGrp)
    (haK : IsLargestSplitSubtorus aK)
    (hBKa : aK ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion = BK.i)
    (fK : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S ⟶ BK.S)
    (hfK : CommGroupScheme.groupHom fK ≫ BK.i =
      (GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
    (αK : B.Apartment →ᵃ[ℝ] BK.Apartment)
    (hαK : αK.linear.comp (rootAnnihilator B.i).mkQ =
      (rootAnnihilator BK.i).mkQ.comp ((cocharacterMapReal fK).comp
        (splitCocharacterBaseChange (K := K) B.S
          B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap))
    (hdK : ∀ x : B.Apartment, dK.embedding (B.apartmentMap x) = BK.apartmentMap (αK x))
    (hαK_fixed : ∀ (x : B.Apartment) (σ : K ≃ₐ[k] K)
      (c : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus))
      (n : ℕ) (b b' : characterLattice BK.S), 0 < n →
      characterLattice.comapHom aK c = n • b →
      characterLattice.comapHom aK (characterLattice.galoisRepresentation k K P.torus σ c) =
        n • b' →
      ∀ g : rationalPoints (baseChanged k K G),
        (αK x).val b' (rationalConjugate k K G σ g) = (αK x).val b g)
    -- `dL` on the apartment of `C.S`
    (aL : CL.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap ℓ L)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)).toGrp)
    (haL : IsLargestSplitSubtorus aL)
    (hCLa : aL ≫ (GroupScheme.baseChange (algebraBaseMap ℓ L)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) = CL.i)
    (fL : (CommGroupScheme.baseChange (algebraBaseMap ℓ L)).obj C.S ⟶ CL.S)
    (hfL : CommGroupScheme.groupHom fL ≫ CL.i =
      (GroupScheme.baseChange (algebraBaseMap ℓ L)).map C.i)
    (αL : C.Apartment →ᵃ[ℝ] CL.Apartment)
    (hαL : αL.linear.comp (rootAnnihilator C.i).mkQ =
      (rootAnnihilator CL.i).mkQ.comp ((cocharacterMapReal fL).comp
        (splitCocharacterBaseChange (K := L) C.S
          C.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap))
    (hdL : ∀ y : C.Apartment, dL.embedding (C.apartmentMap y) = CL.apartmentMap (αL y))
    (hαL_fixed : ∀ (y : C.Apartment) (σ : L ≃ₐ[ℓ] L)
      (c : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap ℓ L)).obj
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)))
      (n : ℕ) (b b' : characterLattice CL.S), 0 < n →
      characterLattice.comapHom aL c = n • b →
      characterLattice.comapHom aL (characterLattice.galoisRepresentation ℓ L
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) σ c) = n • b' →
      ∀ g : rationalPoints (baseChanged ℓ L (baseChanged k ℓ G)),
        (αL y).val b' (rationalConjugate ℓ L (baseChanged k ℓ G) σ g) = (αL y).val b g)
    -- the upper extension of `G_K` to `L`
    (PK : GaloisCompatiblePinningData K K₁ (baseChanged k K G))
    (hjK : (torusCentralizer BK.i).IsRepresentedBy PK.inclusion)
    (hjcK : IsClosedSubgroup PK.inclusion)
    (CL' : IntegerValuationBuildingData (henselianExtensionValuation hvK hHK L)
      (baseChanged K L (baseChanged k K G)))
    (aU : CL'.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap K L)).obj PK.torus).toGrp)
    (haU : IsLargestSplitSubtorus aU)
    (hCaU : aU ≫ (GroupScheme.baseChange (algebraBaseMap K L)).map PK.inclusion = CL'.i)
    (τ : CL'.S ≅ CL.S)
    (hτ : CL'.i ≫ (towerBaseChangeIso k K L G ≪≫ (towerBaseChangeIso k ℓ L G).symm).hom =
      CommGroupScheme.groupHom τ.hom ≫ CL.i)
    (x : B.ReducedBuilding),
    dL.embedding ((quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding x) =
      CL'.buildingComparison CL τ (towerBaseChangeIso k K L G ≪≫ (towerBaseChangeIso k ℓ L G).symm)
        hτ ((quasiSplitFiniteSeparableExtension hvK hHK PK BK hjK hjcK CL' aU haU hCaU).embedding
          (dK.embedding x))

end Langlands.Geometry.Building
