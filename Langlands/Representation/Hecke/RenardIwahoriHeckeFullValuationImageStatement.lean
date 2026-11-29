import Langlands.Representation.Hecke.RenardIwahoriHeckeSubalgebraFinitenessStatement

/-! # Renard's subalgebra finiteness lemma when the split torus supplies the valuation image -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke

/-- Renard V.5.3 with a chamber-compatible transversal and with the actual
split valuation image equal to the centralizer valuation image. The generators
of `A` use the positive uniformizer set and those of `M` use its product
with the transversal. -/
def RenardIwahoriHeckeFullValuationImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI : IsAffineHom G.X.hom := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    haveI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ [T2Space (rationalPoints G)] [MeasurableSpace (rationalPoints G)]
      [BorelSpace (rationalPoints G)]
      (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsAvailableFor F G hG →
      let B := (𝔅.datum F G hG).base
      splitValuationImage B.centralizer.s = ⊤ →
      ∀ ν : cocharacterLattice B.S, IsGenericCocharacter B.i ν →
        ∀ x : B.Apartment, B.apartment.IsSpecialApartmentVertex x →
          let K₀ := B.apartment.specialCompactSubgroup x
          ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
            K.toSubgroup ≤ K₀ →
            (∀ k₀ ∈ K₀, ∀ k ∈ K, k₀ * k * k₀⁻¹ ∈ K) →
            (∀ J : Set (characterLattice B.S), J ⊆ simpleRelativeRoots B.i ν →
              ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : A.toGrp ⟶ B.S.toGrp),
                IsCompatibleStandardSplitComponent B.i ν J A q ∧
                  StandardParabolicBasisMember B.i ν J q K.toSubgroup) →
            ∀ F₀ : Set (rationalPoints B.centralizer.Z),
              IsChamberCompatibleTransversal B.centralizer.s (positiveRelativeRoots B.i ν)
                (parahoricDominantSet B ν) F₀ →
            ∀ (haar : Measure (rationalPoints G)) [haar.IsHaarMeasure],
              let j := rationalPoints.map B.centralizer.j
              let Cplus : Set (rationalPoints B.centralizer.Z) :=
                (C0 B.S B.centralizer.s : Set _) ∩ parahoricDominantSet B ν
              let a := HeckeAlgebra.Corner.massIndicator K hK haar
              let Aalg := Algebra.adjoin ℂ (a '' (j '' Cplus))
              let Malg := Algebra.adjoin ℂ (a '' (j '' (Cplus * F₀)))
              Aalg ≤ Malg ∧
                ∃ (n : ℕ) (D : Fin n → HeckeAlgebra.Corner haar K hK), (∀ k, D k ∈ Malg) ∧
                  ∀ m ∈ Malg, m ∈ Submodule.span ℂ {y | ∃ u ∈ Aalg, ∃ k, y = u * D k}

end Langlands.Hecke
