import Langlands.Geometry.Building.KPMoyPrasadEquivariantFamily

/-! # Proof of the automorphism-equivariant family of Moy–Prasad isomorphisms -/

universe u

open CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (LocalGalois.Separable.inertiaFixedField F)))}
  [IsAffineHom H.X.hom] {B : BuildingData F H} {hT : IsTorus B.centralizer.Z}
  {x : B.Apartment} {r s : NNReal}

/-- By upstairs uniqueness, a product homomorphism is the surjective one with the
depth-`s` kernel. -/
private theorem isMoyPrasadQuotientHom_of_product
    (hExists : UnramifiedMoyPrasadProductExistenceStatement.{u})
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {ψ : B.UnramifiedMoyPrasadHom hT x r s}
    (hψ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak ψ) :
    B.IsMoyPrasadQuotientHom hT x r s ψ := by
  obtain ⟨φ, -, hSurj, hKer, hUnique⟩ := hExists F H B hT x r s hr hrs hs hWeak
  obtain rfl := hUnique ψ hψ
  exact ⟨hSurj, hKer⟩

/-- By upstairs uniqueness, a congruence homomorphism is the surjective one with the
depth-`s` kernel. -/
private theorem isMoyPrasadQuotientHom_of_congruence
    (hExists : UnramifiedMoyPrasadCongruenceExistenceStatement.{u})
    (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    {ψ : B.UnramifiedMoyPrasadHom hT x r s}
    (hψ : B.IsMoyPrasadCongruenceHom hT x ψ) :
    B.IsMoyPrasadQuotientHom hT x r s ψ := by
  obtain ⟨φ, -, hSurj, hKer, hUnique⟩ := (hExists F H B hT x r s hrs hRange).2
  obtain rfl := hUnique ψ hψ
  exact ⟨hSurj, hKer⟩

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {hG : MoyPrasadModelStatement.{u}}
  {hP : P.SatisfiesApartmentAxioms} {h : P.MinimalCongruentCentralizerOrder}
  {x : P.Apartment} {t : P.UnramifiedComparisonTorus} {L : t.ApartmentLift} {r s : NNReal}
  {φ : P.BaseMoyPrasadHom hG hP h x r s}

/-- The lattice equalities, a quotient homomorphism and its compatibility square give an
unramified comparison. -/
private theorem hasUnramifiedMoyPrasadComparison_of
    (hLie : ∀ v : NNReal, L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
      (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice)
    (ψ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s)
    (hQ : L.buildingData.IsMoyPrasadQuotientHom L.centralizer_isTorus (L.e x) r s ψ)
    (hC : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ ψ) :
    P.HasUnramifiedMoyPrasadComparison hG hP h x L φ :=
  ⟨{ lieLattices_eq := hLie, hom := ψ, isQuotientHom := hQ, isCompatible := hC }⟩

end ParahoricBuildingData

/-- In the weakly induced and integer-shift ranges, the specified comparisons form a
family compatible with scalar extension and equivariant under rational automorphisms. -/
theorem moyPrasadEquivariantFamily : MoyPrasadEquivariantFamilyStatement.{u} := by
  intro hCongruenceExists hCongruenceEquivariant hUnramifiedProductExists hBaseProductExists
    hProductEquivariant hTransport F _ _ _ _ G _ P hG hP h r s hr hrs hRange
  rcases hRange with ⟨hWeak, hs⟩ | hIntegerShift
  · have existsAt (x : P.Apartment) :=
      hBaseProductExists F G P hG hP h x r s hr hrs hs hWeak
    choose φ hφ using fun x : P.Apartment => (existsAt x).2
    have specifiedAt (x : P.Apartment) :
        P.IsBaseMoyPrasadProductHom hG hP h x hr hrs hs (φ x) :=
      ((hφ x).2.2 P.unramifiedApartmentLift.1 P.unramifiedApartmentLift.2).1
    refine ⟨φ, fun x => ?_, ?_⟩
    · obtain ⟨_, ψ, hψ, hCompatible⟩ := specifiedAt x
      refine ⟨(hφ x).1, (hφ x).2.1, ?_⟩
      -- The compatible map's type carries the same group up to proof terms; comparing
      -- at reducible transparency avoids unfolding the base-changed group.
      with_reducible
        exact ParahoricBuildingData.hasUnramifiedMoyPrasadComparison_of
          ((existsAt x).1 _ _) ψ
          (MaximalUnramified.BuildingData.isMoyPrasadQuotientHom_of_product
            hUnramifiedProductExists hψ)
          hCompatible
    · intro θ x x' hMaps
      exact hProductEquivariant hTransport F G P hG hP h θ x x' hMaps hWeak
        r s hr hrs hs (φ x) (φ x') (specifiedAt x) (specifiedAt x')
  · have existsAt (x : P.Apartment) :=
      hCongruenceExists.2 F G P hG hP h x r s hrs hIntegerShift
    choose φ hφ using fun x : P.Apartment => (existsAt x).2
    refine ⟨φ, fun x => ?_, ?_⟩
    · obtain ⟨hSpecified, hBaseSurj, hBaseKer, _⟩ := hφ x
      obtain ⟨ψ, hψ, hCompatible⟩ := hSpecified
      refine ⟨hBaseSurj, hBaseKer, ?_⟩
      have hUnramifiedExists := hCongruenceExists.1
      with_reducible
        exact ParahoricBuildingData.hasUnramifiedMoyPrasadComparison_of
          (existsAt x).1 ψ
          (MaximalUnramified.BuildingData.isMoyPrasadQuotientHom_of_congruence
            hUnramifiedExists hrs hIntegerShift hψ)
          hCompatible
    · intro θ x x' hMaps
      exact hCongruenceEquivariant.2 hTransport F G P hG hP h θ x x' hMaps
        r s hrs hIntegerShift (φ x) (φ x') (hφ x).1 (hφ x').1

end Langlands.Geometry.Building
