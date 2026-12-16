import Langlands.Representation.Hecke.RenardIwahoriHeckeFullValuationImageStatement

/-! # Compact support escape separates the module and algebra conclusions of V.5.3 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke

/-- For a transversal containing one, escape of a product of two generator double cosets
preserves the finite left span of the indicators but rules out finite generation of the
algebra they generate. It also excludes the extra hypotheses of the two positive results. -/
def RenardIwahoriHeckeEscapeStatement : Prop :=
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
      ∀ ν : cocharacterLattice B.S, IsGenericCocharacter B.i ν →
        ∀ x : B.Apartment, B.apartment.IsSpecialApartmentVertex x →
          let K₀ := B.apartment.specialCompactSubgroup x
          ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
            K.toSubgroup ≤ K₀ →
            (∀ k₀ ∈ K₀, ∀ k ∈ K, k₀ * k * k₀⁻¹ ∈ K) →
            (∀ J : Set (characterLattice B.S), J ⊆ simpleRelativeRoots B.i ν →
              ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : A.toGrp ⟶ B.S.toGrp),
                BruhatTits.SpecialCompact.IsCompatibleStandardSplitComponent B.i ν J A q ∧
                  BruhatTits.SpecialCompact.StandardParabolicBasisMember B.i ν J q K.toSubgroup) →
            ∀ F₀ : Set (rationalPoints B.centralizer.Z),
              Plancherel.RenardCartan.IsChamberCompatibleTransversal B.centralizer.s
                (positiveRelativeRoots B.i ν) (BruhatTits.Cartan.parahoricDominantSet B ν) F₀ →
            1 ∈ F₀ →
            ∀ (haar : Measure (rationalPoints G)) [haar.IsHaarMeasure],
              let j := rationalPoints.map B.centralizer.j
              let dom := BruhatTits.Cartan.parahoricDominantSet B ν
              let Cplus : Set (rationalPoints B.centralizer.Z) :=
                (Plancherel.RenardCartan.C0 B.S B.centralizer.s : Set _) ∩ dom
              let a : rationalPoints G → HeckeAlgebra.Corner haar K hK :=
                HeckeAlgebra.Corner.massIndicator K hK haar
              let Aalg := Algebra.adjoin ℂ (a '' (j '' Cplus))
              let Malg := Algebra.adjoin ℂ (a '' (j '' (Cplus * F₀)))
              let S := j '' (Cplus * F₀)
              (∀ T : Set (rationalPoints G), IsCompact T →
                ∃ p ∈ S, ∃ q ∈ S, ∃ k ∈ K, p * k * q ∉ (K : Set (rationalPoints G)) * (j '' Cplus) * T) →
              Aalg ≤ Malg ∧
              (∃ (n : ℕ) (D : Fin n → HeckeAlgebra.Corner haar K hK), (∀ k, D k ∈ a '' S) ∧
                ∀ m ∈ Submodule.span ℂ (a '' S),
                  m ∈ Submodule.span ℂ {y | ∃ u ∈ Aalg, ∃ k, y = u * D k}) ∧
              (¬ ∃ (n : ℕ) (D : Fin n → HeckeAlgebra.Corner haar K hK),
                ∀ m ∈ Malg, m ∈ Submodule.span ℂ {y | ∃ u ∈ Aalg, ∃ k, y = u * D k}) ∧
              (¬ (WeakChamberContraction K.toSubgroup (standardUnipotentPoints B.i ν ∅)
                  (standardOppositeUnipotentPoints B.i ν ∅) S ∧
                LeviIntersectionNormalization K.toSubgroup (standardLeviPoints B.i ν ∅) S)) ∧
              splitValuationImage B.centralizer.s ≠ ⊤ ∧
              ¬ RenardIwahoriHeckeSubalgebraFinitenessStatement.{u}

end Langlands.Hecke
