import Langlands.Representation.Aubert.General.CanonicalRationalComplex
import Langlands.Representation.Aubert.General.RationalOppositeParabolic
import Langlands.Representation.Aubert.General.RationalStandardFiniteLength
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength

/-! # Normalized induction from a standard parabolic and from its opposite -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G)
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

/-- Normalized parabolic induction `i_{P_K}` from the standard parabolic
`P_K = M_K ⋉ U_K` of the actual rational points, with the canonical point topology. -/
abbrev canonicalStandardInductionFunctor :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  ∀ (K : Finset (SimpleRoot i ν)),
    SmoothRep.{0, u, w} ℂ (levi i ν K) ⥤ SmoothRep.{0, u, max u w} ℂ (RationalPoint k G.X) :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  fun K => normalizedInductionFunctor.{u, w}
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter hG hi hν K)
    (canonicalStandardUnipotent_isClosed hG i ν hi hν K)

/-- Normalized parabolic induction `i_{P̄}` from the opposite parabolic
`P̄ = M_K ⋉ Ū`, the dynamic parabolic of the inverse of a standard cocharacter
`ζ` of `K`, with the same Levi factor `M_K`. -/
abbrev canonicalOppositeInductionFunctor :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T),
    IsStandardCocharacter i ν (rootSet i ν K) ζ →
    (SmoothRep.{0, u, w} ℂ (levi i ν K) ⥤ SmoothRep.{0, u, max u w} ℂ (RationalPoint k G.X)) :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  fun K ζ hζ => normalizedInductionFunctor.{u, w}
    (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
    (isClosed_oppositeUnipotent_localField i ζ)

/-- Normalized induction from the standard parabolic `P_K` preserves finite length
(Renard VI.6.2, through the dynamic description of `P_K`). -/
theorem canonicalStandardInduction_preservesFiniteLength :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)),
      SmoothRep.PreservesFiniteLength
        (canonicalStandardInductionFunctor.{u, w} hG i ν hi hν K) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro K
  exact standardInduction_preservesFiniteLength_of_dynamic i ν standardCocharacter hG hi hν
    (canonicalStandardUnipotent_isClosed hG i ν hi hν) dynamicInductionFiniteLength K

/-- Normalized induction from the opposite parabolic `P̄` preserves finite length:
`P̄ = M_K ⋉ Ū` is the dynamic decomposition of the inverse of the standard
cocharacter `ζ`, whose centralizer is `M_K`, so Renard VI.6.2 applies. -/
theorem canonicalOppositeInduction_preservesFiniteLength :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ),
      SmoothRep.PreservesFiniteLength
        (canonicalOppositeInductionFunctor.{u, w} hG i ν hi hν K ζ hζ) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro K ζ hζ
  have hM := ((standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ).2.1
  have eM : levi i ν K = (Dynamic.centralizer (Dynamic.inverseCocharacter
      (CommGroupScheme.groupHom ζ ≫ i))).carrier (Over.mk (𝟙 _)) := by
    change (standardLevi i ν (rootSet i ν K)).carrier _ = _
    rw [hM, Dynamic.centralizer_inverseCocharacter]
  have hU : IsClosed ((Dynamic.unipotent (Dynamic.inverseCocharacter
      (CommGroupScheme.groupHom ζ ≫ i))).carrier (Over.mk (𝟙 _)) :
        Set (RationalPoint k G.X)) :=
    isClosed_oppositeUnipotent_localField i ζ
  exact normalizedInductionFunctor_preservesFiniteLength_of_eq _ _
    (dynamic_isSemidirectDecomposition _ _) hU rfl eM rfl
    (dynamicInductionFiniteLength k G hG _ hU)

end Langlands.Aubert.General.RationalPointFamily
