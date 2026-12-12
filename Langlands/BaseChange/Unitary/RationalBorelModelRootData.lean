import Langlands.BaseChange.Unitary.RationalBorelModelRootGeometry

/-! # Root data in valuation coordinates for the adjoint model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.Group.RelativeWeyl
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
private local instance : Mono s.ambient.hom.hom.left := s.maximalSplit.1.mono

namespace OppositeDirection.SplitDirection

/-- The character of the indexed positive nonmultipliable root. -/
abbrev rootCharacter (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) :
    characterLattice s.split :=
  (s.rootIndex i).val

theorem rootCharacter_mem_borelRoots (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) :
    s.rootCharacter i ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel) := by
  rw [s.positiveRoots]
  exact (s.rootIndex i).property.1

private def indexedAmbientRoot (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) :
    relativeRoots s.ambient :=
  ⟨s.rootCharacter i, (s.rootIndex i).property.1.1⟩

/-- Rank-one type and multiplicity from the actual Borel weights. -/
def rootKind (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) : RankOneKind := by
  classical
  let d := Module.finrank k (weightSpace (s.splitToTorus ≫ D.genericTorusToBorel) (s.rootCharacter i))
  exact if ∃ a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel),
      (2 : ℕ) • a = s.rootCharacter i then .multipliable d else .reduced d

theorem rootKind_residueDegree (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) :
    (s.rootKind i).residueDegree =
      Module.finrank k (weightSpace (s.splitToTorus ≫ D.genericTorusToBorel)
        (s.rootCharacter i)) := by
  unfold rootKind
  split <;> rfl

theorem rootKind_eq_multipliable_iff (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) (f : ℕ) :
    s.rootKind i = .multipliable f ↔
      (∃ a ∈ relativeRoots (s.splitToTorus ≫ D.genericTorusToBorel),
        (2 : ℕ) • a = s.rootCharacter i) ∧ (s.rootKind i).residueDegree = f := by
  rw [s.rootKind_residueDegree]
  unfold rootKind
  split <;> simp_all

variable {r : ℕ} (e : cocharacterLattice s.split ≃+ (Fin r → ℤ))

/-- The root functional transported through valuation coordinates. -/
def rootForm (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) : (Fin r → ℤ) →+ ℤ :=
  (latticePairing s.split (s.rootCharacter i)).toAddMonoidHom.comp e.symm.toAddMonoidHom

theorem rootForm_apply (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) (τ : Fin r → ℤ) :
    s.rootForm e i τ = latticePairing s.split (s.rootCharacter i) (e.symm τ) :=
  rfl

private theorem rootForm_injective : Function.Injective (s.rootForm e) := by
  intro i j h
  apply s.rootIndex.injective
  apply Subtype.ext
  apply s.maximalSplit.1.1.isPerfPair_latticePairing.bijective_left.injective
  ext ν
  have he := DFunLike.congr_fun h (e ν)
  simpa only [s.rootForm_apply, AddEquiv.symm_apply_apply] using he

private theorem rootForm_weyl (w : (D.pointBorel C).W)
    (i : Fin (Nat.card s.nonmultipliablePositiveRoots)) :
    ∃ j, (∀ τ, s.rootForm e i ((s.coordinateWeylAction e w (Multiplicative.ofAdd τ)).toAdd) =
        s.rootForm e j τ) ∨
      (∀ τ, s.rootForm e i ((s.coordinateWeylAction e w (Multiplicative.ofAdd τ)).toAdd) =
        -s.rootForm e j τ) := by
  let a := relativeWeylCharacterAction s.ambient (s.weylEquiv w)⁻¹ (s.rootCharacter i)
  have ha := s.weyl_nonmultipliable (s.weylEquiv w)⁻¹
    (s.rootIndex i).property.1.1 (s.rootIndex i).property.2
  have haction (τ : Fin r → ℤ) :
      s.rootForm e i ((s.coordinateWeylAction e w (Multiplicative.ofAdd τ)).toAdd) =
        latticePairing s.split a (e.symm τ) := by
    obtain ⟨ν, rfl⟩ := e.surjective τ
    rw [s.coordinateWeylAction_apply]
    simp only [s.rootForm_apply, AddEquiv.symm_apply_apply, latticePairing_relativeWeyl_right, a]
  rcases s.mem_nonmultipliablePositiveRoots_or_neg ha.1 ha.2 with hp | hn
  · let j := s.rootIndex.symm ⟨a, hp⟩
    have hj : s.rootCharacter j = a := congrArg Subtype.val (s.rootIndex.apply_symm_apply ⟨a, hp⟩)
    exact ⟨j, Or.inl fun τ => by rw [haction, s.rootForm_apply, hj]⟩
  · let j := s.rootIndex.symm ⟨-a, hn⟩
    have hj : s.rootCharacter j = -a := congrArg Subtype.val (s.rootIndex.apply_symm_apply ⟨-a, hn⟩)
    exact ⟨j, Or.inr fun τ => by
      rw [haction, s.rootForm_apply, hj, map_neg, LinearMap.neg_apply, neg_neg]⟩

/-- The positive root data in any integral basis of the maximal split torus. -/
def rootData : RootData ((D.rationalModel C).torusCoordinates s.maximalSplitInTorus e) where
  count := Nat.card s.nonmultipliablePositiveRoots
  root := s.rootForm e
  root_injective := s.rootForm_injective e
  coroot i := e (s.reflections.coroot (s.indexedAmbientRoot i))
  reflection i := s.weylEquiv.symm (QuotientGroup.mk
    (s.reflections.representative (s.indexedAmbientRoot i)))
  coroot_pairing i := by
    change s.rootForm e i (e (s.reflections.coroot (s.indexedAmbientRoot i))) = 2
    rw [s.rootForm_apply, AddEquiv.symm_apply_apply]
    exact s.reflections.pair_self (s.indexedAmbientRoot i)
  kind := s.rootKind
  positive_degree i := by
    rw [s.rootKind_residueDegree]
    exact s.positive_finrank_weightSpace_borel _ (s.rootCharacter_mem_borelRoots i)
  simple := by
    classical
    exact Finset.univ.filter (fun i => ¬ ∃ j l, s.rootForm e i = s.rootForm e j + s.rootForm e l)
  simple_iff i := by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  action := s.coordinateWeylAction e
  valuation_equivariant := s.valuation_equivariant e
  reflection_action i τ := by
    obtain ⟨ν, rfl⟩ := e.surjective τ
    change (s.coordinateWeylAction e
      (s.weylEquiv.symm (QuotientGroup.mk (s.reflections.representative (s.indexedAmbientRoot i))))
      (Multiplicative.ofAdd (e ν))).toAdd =
        e ν - s.rootForm e i (e ν) • e (s.reflections.coroot (s.indexedAmbientRoot i))
    rw [s.coordinateWeylAction_apply, MulEquiv.apply_symm_apply, s.cocharacter_reflection,
      s.rootForm_apply, AddEquiv.symm_apply_apply, map_sub, map_zsmul]
    rfl
  root_action := s.rootForm_weyl e

end OppositeDirection.SplitDirection

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
