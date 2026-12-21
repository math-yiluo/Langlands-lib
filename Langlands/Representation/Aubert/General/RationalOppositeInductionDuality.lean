import Langlands.Representation.Aubert.General.RationalInductionDualityProof
import Langlands.Representation.Aubert.General.RationalOppositeInduction
import Langlands.Representation.Aubert.General.RationalParabolicModulusReduction
import Langlands.Representation.Aubert.General.DynamicInductionExactness
import Langlands.Representation.Aubert.General.DynamicInductionNormalization

/-!
# Induction from the opposite parabolic commutes with the smooth contragredient
-/

noncomputable section

universe u w uG

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Aubert.General

/-- Continuity of the projection of a semidirect decomposition depends only on the three
subgroups: it survives replacing the Levi factor by an equal subgroup. -/
theorem IsSemidirectDecomposition.continuous_projection_of_levi_eq {H : Type uG} [Group H]
    [TopologicalSpace H] {P M M' U : Subgroup H} (h : IsSemidirectDecomposition P M U)
    (h' : IsSemidirectDecomposition P M' U) (e : M' = M) (hc : Continuous h.projection) :
    Continuous h'.projection := by
  subst e
  exact hc

namespace RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- **Opposite induction duality.** Let `G` be connected reductive over a nonarchimedean local
field `k`, `P_K = M_K ⋉ U_K` a standard parabolic, and `P̄ = M_K ⋉ Ū` the opposite parabolic
given by a standard cocharacter `ζ` of `K`. Normalized induction `i_{P̄}` from `P̄` commutes
with the smooth contragredient, naturally in admissible inducing representations:
`(i_{P̄} σ)∨ ≅ i_{P̄}(σ∨)`. -/
theorem canonicalOppositeInductionDuality (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ),
    ∃ E : ∀ (A : SmoothRep.{0, u, w} ℂ (levi i ν K)), A.IsAdmissible →
        (((canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).obj A).contragredient ≅
          (canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).obj A.contragredient),
      ∀ (A B : SmoothRep.{0, u, w} ℂ (levi i ν K))
        (hA : A.IsAdmissible) (hB : B.IsAdmissible) (f : A ⟶ B),
        SmoothRep.contragredientHom
            ((canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).map f) ≫
            (E A hA).hom =
          (E B hB).hom ≫ (canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).map
            (SmoothRep.contragredientHom f) := by
  intro K ζ hζ
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  have := hG.isSeparated
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : SecondCountableTopology (RationalPoint k G.X) :=
    reductiveRationalPoint_secondCountable k G hG
  let χ := Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i)
  let dO := opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
  have hUO := isClosed_oppositeUnipotent_localField i ζ
  have hM := ((standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ).2.1
  have eM : levi i ν K = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    change (standardLevi i ν (rootSet i ν K)).carrier _ = _
    rw [hM, Dynamic.centralizer_inverseCocharacter]
  have hPO : IsClosed (oppositeParabolic i ζ : Set (RationalPoint k G.X)) :=
    isClosed_dynamic_parabolic k G χ
  have hπ : Continuous dO.projection :=
    IsSemidirectDecomposition.continuous_projection_of_levi_eq
      (dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))) dO eM
      (continuous_dynamic_projection k G χ)
  have : CompactSpace (Induction.LeftQuotient (oppositeParabolic i ζ)) :=
    (BruhatTits.dynamicParabolicQuotientCompact k G hG χ).2
  have : LocallyCompactSpace (oppositeParabolic i ζ) := hPO.locallyCompactSpace
  have : LocallyCompactSpace (oppositeUnipotent i ζ) := hUO.locallyCompactSpace
  have : LocallyCompactSpace (levi i ν K) :=
    (dO.isClosed_levi_of_continuous_projection hPO hπ).locallyCompactSpace
  have hunimod := rationalReductiveUnimodularity k G hG standardCocharacter
  have hMod : ∀ m : levi i ν K, Measure.modularCharacter m = 1 :=
    standardLevi_modularCharacter_eq_one i ν rationalReductiveUnimodularity
      GroupScheme.dynamicCentralizerReductive standardCocharacter hG hi hν K
  have hδU : IsUnimodularModulus (oppositeUnipotent i ζ) hUO :=
    DynamicNormalization.dynamicUnipotent_isUnimodular k G hG χ hUO
  have hδ : ∀ q : oppositeParabolic i ζ, Measure.modularCharacter q =
      (HaarModulus.closedRestrictCharacter (oppositeUnipotent i ζ) hUO
        (oppositeParabolic i ζ) dO.le_normalizer q : ℝ≥0) := by
    intro q
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      dO.modularCharacter_eq_restrictCharacter_of_unimodular hπ hMod hδU q
  borelize (RationalPoint k G.X)
  exact exists_natural_of_compactSpace dO hUO hPO hπ hunimod hδ

/-- The isomorphisms `(i_{P̄} σ)∨ ≅ i_{P̄}(σ∨)` provided by
`canonicalOppositeInductionDuality`, one for each admissible representation `σ` of `M_K(k)`.
They are natural in `σ` by `canonicalOppositeInductionDualityIso_natural`. -/
def canonicalOppositeInductionDualityIso (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)
      (A : SmoothRep.{0, u, w} ℂ (levi i ν K)), A.IsAdmissible →
        (((canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).obj A).contragredient ≅
          (canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).obj A.contragredient) :=
  fun K ζ hζ => (canonicalOppositeInductionDuality.{u, w} hG i ν hi hν K ζ hζ).choose

/-- Naturality of `canonicalOppositeInductionDualityIso` in morphisms of admissible
representations of `M_K(k)`. -/
theorem canonicalOppositeInductionDualityIso_natural (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)
      (A B : SmoothRep.{0, u, w} ℂ (levi i ν K))
      (hA : A.IsAdmissible) (hB : B.IsAdmissible) (f : A ⟶ B),
      SmoothRep.contragredientHom
          ((canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).map f) ≫
          (canonicalOppositeInductionDualityIso.{u, w} hG i ν hi hν K ζ hζ A hA).hom =
        (canonicalOppositeInductionDualityIso.{u, w} hG i ν hi hν K ζ hζ B hB).hom ≫
          (canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ).map
            (SmoothRep.contragredientHom f) :=
  fun K ζ hζ => (canonicalOppositeInductionDuality.{u, w} hG i ν hi hν K ζ hζ).choose_spec

end RationalPointFamily

end Langlands.Aubert.General
