import Langlands.BaseChange.Unitary.RationalBorelModelRootData
import Langlands.GroupScheme.Rational.MultipliableRelativeRootMultiplicityStatement

/-! # Rational root coordinates for the adjoint Borel model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} {D : M.IntegralAdjointPair}
  {C : D.OppositeDirection} (s : C.SplitDirection)

private local instance : TopologicalSpace D.Points := D.pointTopology
private local instance : IsAffineHom D.genericGroup.X.hom := D.genericReductive.isAffineHom
private local instance : IsAffineHom D.genericBorel.X.hom := D.genericBorelAffine

namespace OppositeDirection.SplitDirection

private theorem half_mem_borelRoots (i : Fin (Nat.card s.nonmultipliablePositiveRoots))
    {f : ℕ} {a : characterLattice s.split} (hkind : s.rootKind i = .multipliable f)
    (ha : (2 : ℕ) • a = s.rootCharacter i) :
    a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) := by
  obtain ⟨⟨b, hb, heq⟩, _⟩ := (s.rootKind_eq_multipliable_iff i f).mp hkind
  have hab : a = b := by
    apply s.maximalSplit.1.1.isPerfPair_latticePairing.bijective_left.injective
    ext ν
    have he := DFunLike.congr_fun (congrArg (latticePairing s.split) (ha.trans heq.symm)) ν
    simp only [two_nsmul, map_add, LinearMap.add_apply] at he
    omega
  exact hab.symm ▸ hb

private theorem borelRoots_complete (a : characterLattice s.split) :
    a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) ↔
      (∃ i, a = s.rootCharacter i) ∨ ∃ i f,
        s.rootKind i = .multipliable f ∧ (2 : ℕ) • a = s.rootCharacter i := by
  constructor
  · intro ha
    rcases s.mem_nonmultipliablePositiveRoots_or_double ha with h | h
    · let i := s.rootIndex.symm ⟨a, h⟩
      exact Or.inl ⟨i, (congrArg Subtype.val (s.rootIndex.apply_symm_apply ⟨a, h⟩)).symm⟩
    · let i := s.rootIndex.symm ⟨(2 : ℕ) • a, h⟩
      have hi : (2 : ℕ) • a = s.rootCharacter i :=
        (congrArg Subtype.val (s.rootIndex.apply_symm_apply ⟨(2 : ℕ) • a, h⟩)).symm
      exact Or.inr ⟨i, (s.rootKind i).residueDegree,
        (s.rootKind_eq_multipliable_iff _ _).mpr ⟨⟨a, ha, hi⟩, rfl⟩, hi⟩
  · rintro (⟨i, rfl⟩ | ⟨i, f, hk, ha⟩)
    · exact s.rootCharacter_mem_borelRoots i
    · exact s.half_mem_borelRoots i hk ha

private theorem half_borelMultiplicity (hMultiplicity : MultipliableRelativeRootMultiplicityStatement.{u})
    (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) (f : ℕ) (a : characterLattice s.split)
    (hkind : s.rootKind i = .multipliable f) (ha : (2 : ℕ) • a = s.rootCharacter i) :
    Module.finrank k (weightSpace (s.splitToTorus ≫ D.genericTorusToBorel) a) = 2 * f := by
  have hroot := (s.mem_borelRoots_iff a).mp (s.half_mem_borelRoots i hkind ha)
  have hdouble := (s.mem_borelRoots_iff ((2 : ℕ) • a)).mp
    (ha.symm ▸ s.rootCharacter_mem_borelRoots i)
  have hdeg := ((s.rootKind_eq_multipliable_iff i f).mp hkind).2
  rw [s.finrank_weightSpace_borel a hroot.2.le,
    hMultiplicity k D.genericGroup D.genericReductive s.split D.genericTorus
      s.ambient s.maximalSplit (D.genericTorusToBorel ≫ D.genericBorelMap)
      D.genericBorelPair.2 s.centralizer_eq a hroot.1 hdouble.1,
    ← s.finrank_weightSpace_borel _ hdouble.2.le, ha, ← s.rootKind_residueDegree, hdeg]

/-- Rational root coordinates for the algebraic adjoint Borel model. -/
def rationalRootModel (hMultiplicity : MultipliableRelativeRootMultiplicityStatement.{u})
    {r : ℕ} (e : cocharacterLattice s.split ≃+ (Fin r → ℤ)) :
    RationalRootModel (D.rationalModel C) (s.rootData e) where
  split := s.split
  splitToTorus := s.splitToTorus
  maximalSplit := s.maximalSplit
  lattice := e
  uniformizer := SplitTorusValuation.uniformizerUnit k
  ord_uniformizer := uniformizerUnit_discreteValuation
  valuation_uniformizer := (D.rationalModel C).torusCoordinates_valuation_uniformizer
    s.maximalSplitInTorus e
  q_eq := rfl
  positiveRoots := s.rootCharacter
  pairing i ν := by
    change s.rootForm e i (e ν) = latticePairing s.split (s.rootCharacter i) ν
    rw [s.rootForm_apply, AddEquiv.symm_apply_apply]
  nonmultipliable i := fun h =>
    (s.rootIndex i).property.2 ((s.double_mem_borelRoots_iff (s.rootCharacter_mem_borelRoots i)).mp h)
  positiveRoots_complete := s.borelRoots_complete
  rootMultiplicity i := (s.rootKind_residueDegree i).symm
  halfRootMultiplicity := s.half_borelMultiplicity hMultiplicity
  halfRoot_exists i f h := by
    obtain ⟨⟨a, _, ha⟩, _⟩ := (s.rootKind_eq_multipliable_iff i f).mp h
    exact ⟨a, ha⟩
  oppositeBorel := C.oppositeBorel
  torusToOpposite := C.torusToOpposite
  oppositeMap := C.oppositeMap
  torus_eq := C.torusToOpposite_comp
  isOppositePair := ⟨C.opposite, by
    rw [C.torusToOpposite_comp]
    exact D.genericBorelPair.2⟩
  opposite_affine := C.oppositeAffine
  oppositeRoots := s.oppositeRoots
  oppositeRadical := C.oppositeRadical
  oppositeRadicalMap := C.oppositeRadicalMap
  isOppositeRadical := C.isOppositeRadical
  opposite_eq := Subgroup.map_id _

end OppositeDirection.SplitDirection

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
