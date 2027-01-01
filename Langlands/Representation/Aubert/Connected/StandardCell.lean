import Langlands.Representation.Aubert.General.RationalOppositeCellUnit
import Langlands.Representation.Aubert.General.RationalFaceComparison

/-! # Standard induction followed by Jacquet restriction along the opposite radical -/

noncomputable section
open scoped Classical CategoryTheory.MonObj NNReal
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u v
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν K
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ

/-- The open-cell conditions for the standard parabolic with opposite radical. -/
theorem rationalStandardCell_hypotheses :
    Continuous (std).projection ∧
    (∀ x : RationalPoint k G.X, x ∈ parabolic i ν K → x ∈ oppositeUnipotent i ζ → x = 1) ∧
    (∀ W : OpenSubgroup (RationalPoint k G.X), ∃ L : OpenSubgroup (RationalPoint k G.X),
      IsCompact (L : Set (RationalPoint k G.X)) ∧
        IsOppositeCellLevel (parabolic i ν K) (oppositeUnipotent i ζ) L ∧ L ≤ W) ∧
    (∀ m : levi i ν K,
      ((HaarModulus.closedInverseHalfCharacter (oppositeUnipotent i ζ) (closedN) (levi i ν K)
        (opp).levi_le_normalizer m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter (unipotent i ν K) (closedU) (parabolic i ν K)
        (std).le_normalizer ⟨m, (std).levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter (oppositeUnipotent i ζ)
        (closedN) (levi i ν K) (opp).levi_le_normalizer) m : ℂˣ) : ℂ) = 1) := by
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  refine ⟨continuous_standard_projection i ν standardCocharacter hG hi hν K, ?_, ?_, ?_⟩
  · intro x hxP hxN
    have hStd := (standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
      (rootSet_subset i ν K)).2 ζ hζ
    change x ∈ (standardParabolic i ν (rootSet i ν K)).carrier (Over.mk (𝟙 _)) at hxP
    rw [hStd.1] at hxP
    exact Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
      (CommGroupScheme.groupHom ζ ≫ i) hxN hxP
  · intro W
    obtain ⟨g, _, hbasis⟩ := rationalOppositeIwahoriBasisStatement k G hG T i hi ν hν
      standardCocharacter K (closedU) ζ hζ
    obtain ⟨L, hL, hLW, _, hLower⟩ := hbasis (W : Set (RationalPoint k G.X)) W.isOpen W.one_mem
    exact ⟨L, hL, exists_mul_of_isIwahoriContraction (std).levi_le (std).unipotent_le hLower,
      fun _ hx => hLW hx⟩
  · intro m
    have hrec := rationalOppositeHaarReciprocity k G hG T i hi ν hν standardCocharacter K
      (closedU) ζ hζ m
    let δ := HaarModulus.closedRestrictCharacter (oppositeUnipotent i ζ) (closedN) (levi i ν K)
      (opp).levi_le_normalizer
    let φ := Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom
    let sqr := Units.map NNReal.sqrtHom.toMonoidHom
    have he : HaarModulus.closedHalfCharacter (unipotent i ν K) (closedU) (parabolic i ν K)
        (std).le_normalizer ⟨m, (std).levi_le m.property⟩ = Jacquet.inverseHalfCharacter δ m := by
      change φ (sqr (HaarModulus.closedRestrictCharacter (unipotent i ν K)
        (closedU) (levi i ν K) (std).levi_le_normalizer m)) = (φ (sqr (δ m)))⁻¹
      rw [eq_inv_of_mul_eq_one_left hrec, map_inv, map_inv]
    change ((Jacquet.inverseHalfCharacter δ m : ℂˣ) : ℂ) * _ *
      ((Jacquet.complexCharacter δ m : ℂˣ) : ℂ) = 1
    rw [he, ← pow_two]
    have hs := congrArg (fun z : ℂˣ => (z : ℂ)) (Jacquet.inverseHalfCharacter_sq δ m)
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hs
    rw [hs, inv_mul_cancel₀ (Units.ne_zero _)]

/-- Standard induction followed by opposite Jacquet restriction, with the open-cell
map normalized by Haar measure on the opposite unipotent radical. -/
def rationalStandardCellUnit :
    𝟭 (SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K)) ⟶
      normalizedInductionFunctor.{u,max (u+1) v} (std) (closedU) ⋙
        jacquetFunctor.{u,max (u+1) v} (opp) (closedN) :=
  letI : MeasurableSpace (oppositeUnipotent i ζ) := borel _
  letI : BorelSpace (oppositeUnipotent i ζ) := ⟨rfl⟩
  letI : LocallyCompactSpace (oppositeUnipotent i ζ) := (closedN).locallyCompactSpace
  let h := rationalStandardCell_hypotheses hG i ν hi hν K ζ hζ
  oppositeCellUnit.{u,max (u+1) v} (std) (closedU) (closedN) (opp).levi_le_normalizer
    Measure.haar h.1 h.2.1 h.2.2.1 h.2.2.2

end Langlands.Aubert.General.RationalPointFamily.Connected
