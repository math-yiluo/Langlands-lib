import Langlands.Representation.Homological.CentralSupport
import Langlands.Representation.Plancherel.RationalNormKernelCentralCover
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.GroupScheme.Rational.RelativeRank
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # The shift by the rank of rational characters in smooth regular Ext -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme Plancherel Plancherel.RenardCartan
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep.SupportCondition

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)

include hG in
/-- A single positive integer clears the denominators for realizing all
integral linear forms on rational characters by central points. -/
theorem central_valuation_multiple :
    ∃ N : ℕ, 0 < N ∧ ∀ f : rationalCharacters G →ₗ[ℤ] ℤ,
      ∃ z : Subgroup.center (rationalPoints G), ∀ χ : rationalCharacters G,
        (rationalCharacterValuation G z).toAdd χ = N • f χ := by
  obtain ⟨A, s, hs⟩ := (splitComponentStatement k G hG).1
  obtain ⟨hinj, hfin⟩ := GroupScheme.characterRestriction k G hG A s hs
  let := CocharacterUniformizer.latticePairing_isPerfPair k A hs.1.1.1
  let N := (characterRestrict s).range.index
  refine ⟨N, Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero, fun f => ?_⟩
  let e := AddMonoidHom.ofInjective hinj
  let m : characterLattice A →+ (characterRestrict s).range :=
    { toFun := fun α => ⟨N • (rationalCharacters.equivCharacterLattice A).symm α,
        AddSubgroup.nsmul_index_mem _ _⟩
      map_zero' := by ext; simp
      map_add' := fun α β => by ext; simp }
  let ν := f.comp (e.symm.toAddMonoidHom.comp m).toIntLinearMap
  obtain ⟨c, hc⟩ := (LinearMap.IsPerfPair.bijective_right (latticePairing A)).surjective ν
  let t := uniformizerSection A (Multiplicative.ofAdd c)
  refine ⟨⟨rationalPoints.map s t, hs.1.range_le_center ⟨t, rfl⟩⟩, fun χ => ?_⟩
  change (rationalCharacterValuation G (rationalPoints.map s
    (uniformizerSection A (Multiplicative.ofAdd c)))).toAdd χ = _
  rw [rationalCharacterValuation_map_uniformizerSection]
  have hν := LinearMap.congr_fun hc (rationalCharacters.equivCharacterLattice A
    (characterRestrict s χ))
  change latticePairing A _ c = ν _ at hν
  rw [hν]
  have he : e.symm (m (rationalCharacters.equivCharacterLattice A (characterRestrict s χ))) =
      N • χ := by
    apply e.injective
    rw [AddEquiv.apply_symm_apply, map_nsmul]
    apply Subtype.ext
    change N • (rationalCharacters.equivCharacterLattice A).symm
        (rationalCharacters.equivCharacterLattice A (characterRestrict s χ)) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  change f (e.symm (m _)) = _
  rw [he, map_nsmul]

/-- Rational character valuations in an integral basis, with central points
realizing a positive multiple of each dual coordinate. -/
def rationalCentralCoordinates {I : Type w} (b : Module.Basis I ℤ (rationalCharacters G)) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    CentralCoordinates (RationalPoint k G.X) I := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let N := (central_valuation_multiple G hG).choose
  have hN : 0 < N := (central_valuation_multiple G hG).choose_spec.1
  let z (i : I) := ((central_valuation_multiple G hG).choose_spec.2 (b.coord i)).choose
  have hz (i : I) (χ : rationalCharacters G) :
      (rationalCharacterValuation G (z i)).toAdd χ = N • (b.coord i χ) :=
    ((central_valuation_multiple G hG).choose_spec.2 (b.coord i)).choose_spec χ
  refine {
    height := fun i g => (rationalCharacterValuation G g).toAdd (b i)
    mul := fun i x y => by rw [map_mul, toAdd_mul, AddMonoidHom.add_apply]
    lc := fun i => (isLocallyConstant_rationalOrderCharacter G (b i)).comp Multiplicative.toAdd
    axis := z
    pos := ?_
    off := ?_
    kernel := ?_ }
  · intro i
    rw [hz]
    simpa using hN
  · intro i j hij
    rw [hz]
    simp [Module.Basis.coord_apply, Ne.symm hij]
  · convert isCompact_rationalCommonNormKernel_inf_center G hG using 1
    ext g
    change (_ ∧ _) ↔ g ∈ rationalCommonNormKernel G ∧ g ∈ Subgroup.center (rationalPoints G)
    rw [mem_rationalCommonNormKernel_iff_valuation]
    constructor
    · rintro ⟨hg, h⟩
      have he : (rationalCharacterValuation G g).toAdd.toIntLinearMap = 0 := b.ext fun i => h i
      exact ⟨fun χ => LinearMap.congr_fun he χ, hg⟩
    · exact fun h => ⟨h.2, fun i => h.1 (b i)⟩

/-- Vanishing below the rational character rank and the reduction of the
remaining degrees to support compact modulo the centre. -/
theorem rational_regularExt_shift :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : TotallyDisconnectedSpace (RationalPoint k G.X) :=
      rationalPoint_totallyDisconnectedSpace_of_localField k G.X
    letI := SmoothRep.enoughProjectives.{u, max (u + 1) v} (RationalPoint k G.X)
    let Q := SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
    let r := rationalCharacterRank G
    (∀ n : ℕ, n < r → ∀ X : Q.FullSubcategory,
      IsZero ((SmoothRep.regularExt.{u, max (u + 1) v} (RationalPoint k G.X) n).obj (op X.obj))) ∧
    ∀ q : ℕ, Nonempty
      (Q.ι.op ⋙ SmoothRep.regularExt.{u, max (u + 1) v} (RationalPoint k G.X) (r + q) ≅
        Q.ι.op ⋙ (modCenter (RationalPoint k G.X)).dual.{u,max (u + 1) v}.rightDerived q) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  have : T2Space k := BruhatTits.localField_t2Space k
  have : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  have : TotallyDisconnectedSpace (RationalPoint k G.X) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k G.X
  have : SecondCountableTopology (RationalPoint k G.X) := reductiveRationalPoint_secondCountable k G hG
  have : SigmaCompactSpace (RationalPoint k G.X) := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨hf, hfin⟩ := rationalCharacterLattice k G hG
  let b := Module.finBasis ℤ (rationalCharacters G)
  have h := CentralCoordinates.regularExt_shift.{u, max (u + 1) v, 0}
    (rationalCentralCoordinates G hG b)
  rw [Fintype.card_fin, ← Module.finrank_baseChange (R := ℚ)] at h
  exact h

end Langlands.Aubert.General.RationalPointFamily
