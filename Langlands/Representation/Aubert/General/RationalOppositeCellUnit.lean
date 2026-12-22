import Langlands.Representation.Aubert.General.OppositeCellUnit
import Langlands.Representation.Aubert.General.RationalOppositeInductionDuality
import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction
import Langlands.Representation.Aubert.General.RationalOppositeIwahoriBasisProof
import Langlands.Representation.Aubert.General.RationalOppositeHaarReciprocityProof

/-!
# The open-cell unit for the opposite of a standard parabolic

For a standard parabolic `P_K = M_K ⋉ U_K` of the rational points of a connected reductive
group over a nonarchimedean local field, and the opposite parabolic `P̄ = M_K ⋉ Ū` given by a
standard cocharacter `ζ` of `K`, the general open-cell unit gives a natural map
`σ → r_{P_K}(i_{P̄} σ)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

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

/-- The hypotheses of the general open-cell unit `oppositeCellUnit`, for the opposite
parabolic `P̄ = M_K ⋉ Ū` of a standard cocharacter `ζ` of `K` and the standard radical
`U_K`: the Levi projection of `P̄` is continuous; `P̄ ∩ U_K = 1`; the compact open subgroups
`L = (L ∩ P̄)(L ∩ U_K)` are cofinal; the opposite modulus balance
`δ_{U_K}^{-1/2} δ_{Ū}^{1/2} δ_{U_K} = 1` holds on `M_K`; and `P̄ \ G` is compact. -/
theorem rationalOppositeCell_hypotheses :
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
      Continuous
          (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ).projection ∧
        (∀ x : RationalPoint k G.X, x ∈ oppositeParabolic i ζ → x ∈ unipotent i ν K → x = 1) ∧
        (∀ W : OpenSubgroup (RationalPoint k G.X), ∃ L : OpenSubgroup (RationalPoint k G.X),
          IsCompact (L : Set (RationalPoint k G.X)) ∧
            IsOppositeCellLevel (oppositeParabolic i ζ) (unipotent i ν K) L ∧ L ≤ W) ∧
        (∀ m : levi i ν K,
          ((HaarModulus.closedInverseHalfCharacter (unipotent i ν K)
              (canonicalStandardUnipotent_isClosed hG i ν hi hν K) (levi i ν K)
              (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
                hG hi hν K).levi_le_normalizer m : ℂˣ) : ℂ) *
            ((HaarModulus.closedHalfCharacter (oppositeUnipotent i ζ)
              (isClosed_oppositeUnipotent_localField i ζ) (oppositeParabolic i ζ)
              (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ
                hζ).le_normalizer
              ⟨m, (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ
                hζ).levi_le m.property⟩ : ℂˣ) : ℂ) *
            ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter (unipotent i ν K)
              (canonicalStandardUnipotent_isClosed hG i ν hi hν K) (levi i ν K)
              (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
                hG hi hν K).levi_le_normalizer) m : ℂˣ) : ℂ) = 1) ∧
        CompactSpace (Induction.LeftQuotient (oppositeParabolic i ζ)) := by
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
  let χ := Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i)
  let dO := opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
  let dS := isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
    hG hi hν K
  have hS := canonicalStandardUnipotent_isClosed hG i ν hi hν K
  have hStd := (standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ
  have eM : levi i ν K = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    change (standardLevi i ν (rootSet i ν K)).carrier _ = _
    rw [hStd.2.1, Dynamic.centralizer_inverseCocharacter]
  refine ⟨?_, ?_, ?_, ?_, (BruhatTits.dynamicParabolicQuotientCompact k G hG χ).2⟩
  · exact IsSemidirectDecomposition.continuous_projection_of_levi_eq
      (dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))) dO eM
      (continuous_dynamic_projection k G χ)
  · intro x hxP hxU
    have hxU' : x ∈ (Dynamic.unipotent (Dynamic.oppositeCocharacter χ)).carrier
        (Over.mk (𝟙 _)) := by
      have e : Dynamic.oppositeCocharacter χ = CommGroupScheme.groupHom ζ ≫ i :=
        Dynamic.oppositeCocharacter_oppositeCocharacter _
      rw [e, ← hStd.2.2]
      exact hxU
    exact Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ hxU' hxP
  · intro W
    obtain ⟨g, -, hbasis⟩ := rationalOppositeIwahoriBasisStatement k G hG T i hi ν hν
      standardCocharacter K hS ζ hζ
    obtain ⟨L, hL, hLW, hUpper, -⟩ :=
      hbasis (W : Set (RationalPoint k G.X)) W.isOpen W.one_mem
    refine ⟨L, hL, ?_, fun x hx => hLW hx⟩
    intro x hx
    obtain ⟨l, hl, m, hm, u, hu, rfl⟩ := hUpper.factor x hx
    exact ⟨l * m, (oppositeParabolic i ζ).mul_mem (dO.2.1 hl.2) (dO.1 hm.2), u, hu.2, hu.1,
      rfl⟩
  · intro m
    have hrec := rationalOppositeHaarReciprocity k G hG T i hi ν hν standardCocharacter K hS
      ζ hζ m
    let δ := HaarModulus.closedRestrictCharacter (unipotent i ν K) hS (levi i ν K)
      dS.levi_le_normalizer
    let φ := Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom
    let sqr := Units.map NNReal.sqrtHom.toMonoidHom
    have hinv := eq_inv_of_mul_eq_one_right hrec
    have he : HaarModulus.closedHalfCharacter (oppositeUnipotent i ζ)
        (isClosed_oppositeUnipotent_localField i ζ) (oppositeParabolic i ζ) dO.le_normalizer
        ⟨m, dO.levi_le m.property⟩ = Jacquet.inverseHalfCharacter δ m := by
      change φ (sqr (HaarModulus.closedRestrictCharacter (oppositeUnipotent i ζ)
          (isClosed_oppositeUnipotent_localField i ζ) (levi i ν K) dO.levi_le_normalizer m)) =
        (φ (sqr (δ m)))⁻¹
      rw [hinv, map_inv, map_inv]
    change ((Jacquet.inverseHalfCharacter δ m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter (oppositeUnipotent i ζ)
        (isClosed_oppositeUnipotent_localField i ζ) (oppositeParabolic i ζ) dO.le_normalizer
        ⟨m, dO.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter δ m : ℂˣ) : ℂ) = 1
    rw [he, ← pow_two]
    have hs := congrArg (fun z : ℂˣ => (z : ℂ)) (Jacquet.inverseHalfCharacter_sq δ m)
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hs
    rw [hs, inv_mul_cancel₀ (Units.ne_zero _)]

/-- **The open-cell unit for the opposite parabolic.** The natural transformation
`σ → r_{P_K}(i_{P̄} σ)` from the identity to normalized induction from the opposite parabolic
`P̄ = M_K ⋉ Ū` followed by the normalized Jacquet functor of the standard parabolic
`P_K = M_K ⋉ U_K`: the general `oppositeCellUnit`, with a Haar measure on `U_K`. -/
def rationalOppositeCellUnit (K : Finset (aubertRoots hG i ν)) (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    𝟭 (SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K)) ⟶
      canonicalOppositeInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ζ hζ ⋙
        jacquetFunctor.{u, max (u + 1) v}
          (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
            hG hi hν K)
          (canonicalStandardUnipotent_isClosed hG i ν hi hν K) :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  letI : MeasurableSpace (unipotent i ν K) := borel _
  haveI : BorelSpace (unipotent i ν K) := ⟨rfl⟩
  haveI : LocallyCompactSpace (unipotent i ν K) :=
    (canonicalStandardUnipotent_isClosed hG i ν hi hν K).locallyCompactSpace
  oppositeCellUnit.{u, max (u + 1) v}
    (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
    (isClosed_oppositeUnipotent_localField i ζ)
    (canonicalStandardUnipotent_isClosed hG i ν hi hν K)
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
      hG hi hν K).levi_le_normalizer
    Measure.haar
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.2.1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.2.2.1

/-- **Range of the open-cell unit for the opposite parabolic.** The `U_K`-Jacquet class of
every function of `i_{P̄} σ` supported in the open cell `P̄ U_K` is the image of a vector of
`σ` under `rationalOppositeCellUnit`. -/
theorem rationalOppositeCellUnit_range (K : Finset (aubertRoots hG i ν)) (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K))
      (f : (canonicalOppositeInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ζ hζ).obj A),
      (∀ g : RationalPoint k G.X,
        Induction.eval (oppositeParabolic i ζ)
            (inducingRepresentation
              (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
              (isClosed_oppositeUnipotent_localField i ζ) A) f g ≠ 0 →
          ∃ p ∈ oppositeParabolic i ζ, ∃ u ∈ unipotent i ν K, g = p * u) →
      ∃ x : A, SmoothRep.hom ((rationalOppositeCellUnit.{u, v} hG i ν hi hν K ζ hζ).app A) x =
        Jacquet.Localization.mk
          ((canonicalOppositeInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ζ hζ).obj
            A).representation (unipotent i ν K) 1 f := by
  intro A f hf
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  let : MeasurableSpace (unipotent i ν K) := borel _
  have : BorelSpace (unipotent i ν K) := ⟨rfl⟩
  have : LocallyCompactSpace (unipotent i ν K) :=
    (canonicalStandardUnipotent_isClosed hG i ν hi hν K).locallyCompactSpace
  have := (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.2.2.2
  exact oppositeCellUnit_range.{u, max (u + 1) v}
    (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
    (isClosed_oppositeUnipotent_localField i ζ)
    (canonicalStandardUnipotent_isClosed hG i ν hi hν K)
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
      hG hi hν K).levi_le_normalizer
    Measure.haar
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.2.1
    (rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ).2.2.2.1 A f hf

end Langlands.Aubert.General.RationalPointFamily
