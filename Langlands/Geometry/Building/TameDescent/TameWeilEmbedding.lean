import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent

/-! # Positive depth and the embedding across maximal unramified fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

/-- Descent through a cyclic extension, conditional on the comparison of the
minimal congruent filtrations on tori under Weil restriction. The upper group
may be presented through any isomorphism with the scalar extension. -/
def TameWeilEmbeddingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l],
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      ∀ [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
        (d : ℕ), 0 < d → ¬ ringChar 𝓀[F] ∣ Module.finrank K L →
        (∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
            (Units.map (algebraMap K L).toMonoidHom a) =
          (d : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a) →
        (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r)) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
        (_hG : IsConnectedReductive G)
        (Q : GroupScheme (Spec (CommRingCat.of L))) [IsAffineHom Q.X.hom]
        (f : Q ≅ baseChanged K L G)
        (B : MaximalUnramified.BuildingData F G) (hZB : IsTorus B.centralizer.Z)
        (C : MaximalUnramified.BuildingData l Q) (hZC : IsTorus C.centralizer.Z)
        (ρ : (L ≃ₐ[K] L) →* Equiv.Perm C.ReducedBuilding),
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints Q) (a : C.Apartment ≃ᵃ[ℝ] C.Apartment),
          C.apartment.IsChartIso C.apartment ((rationalPoints.map f.inv).comp
            ((rationalConjugate K L G σ).toMonoidHom.comp (rationalPoints.map f.hom))) t a (ρ σ)) →
      ∃ I : B.ReducedBuilding → C.ReducedBuilding, Function.Injective I ∧
        (∀ (g : rationalPoints G) y, I (g • y) =
          rationalPoints.map f.inv (rationalExtend K L G g) • I y) ∧
        Set.range I = {y | ∀ σ, ρ σ y = y} ∧
        ∀ g : rationalPoints G, ∃ (h : rationalPoints Q) (a : B.Apartment →ᵃ[ℝ] C.Apartment),
          (∀ x, I (g • B.apartmentMap x) = h • C.apartmentMap (a x)) ∧
          ∀ (x : B.Apartment) (r : ℝ≥0), 0 < r →
            let M := (B.minimalCongruentMoyPrasad hZB x r).map (MulAut.conj g).toMonoidHom
            let N := ((C.minimalCongruentMoyPrasad hZC (a x) (d * r)).map
              (MulAut.conj h).toMonoidHom).map (rationalPoints.map f.hom)
            N.comap (rationalExtend K L G) = M ∧
              ∀ σ : L ≃ₐ[K] L, N.map (rationalConjugate K L G σ).toMonoidHom = N

end Langlands.Geometry.Building
