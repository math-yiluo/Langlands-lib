import Langlands.Representation.RealReductive.ComponentInfinitesimalCharacter
import Langlands.Representation.RealReductive.CayleyWallCoefficientTranslation
import Langlands.Representation.RealReductive.CayleyRankOneCriterion
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentralCharacter
import Langlands.Representation.RealReductive.TranslationEquivalence

/-! # Infinitesimal characters on the two sides of wall coefficient translation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup
section Component
variable (R) {δ : HilbertRepresentation.{v,w} G} {t : LieSubalgebra ℝ R.lieAlgebra}
local notation "D" => R.identityComponent

set_option maxHeartbeats 1600000 in
/-- A connected parameter on a compact Cartan determines the infinitesimal
character on the full group, with the same Cartan and parameter. -/
theorem hasSpecifiedInfinitesimalCharacter_of_connectedDiscreteSeriesParameter
    [MeasurableSpace G] [BorelSpace G] {h₀ : R.zeroGroup = ⊤} {m : Measure R.zeroGroup}
    {lam : t →ₗ[ℝ] ℂ} (hR : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hd : R.IsIrreducibleDiscreteSeries δ)
    (hp : R.HasConnectedDiscreteSeriesParameter h₀ m δ t lam) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R δ.toFrechet)
      (R.cartanSliceParameterCharacter ht.1 (R.cartanSliceForm t lam)) := by
  obtain ⟨σ,hσ,j,hj⟩ := hp
  let : Nontrivial σ.Space := hσ.2.2.2.2.1.1
  let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hΔ := (compactCartanCharacterData (D) _ hσ.1).2.2.2.1 _ hσ.2.2.1
  have hχ := (D).hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter hσ.1 hΔ hσ rfl
  have hrep := R.representsCartanCharacter_identityComponent ht.1
    ((D).cartanSliceParameterCharacter_compact hσ.1 hΔ (R.identityComponentCartanFormEquiv t lam))
  have he : (R.identityComponentCartanFormEquiv t lam).comp
      (R.identityComponentCartanEquiv t).toLinearEquiv.toLinearMap = lam := by
    ext1 x
    change lam ((R.identityComponentCartanEquiv t).symm (R.identityComponentCartanEquiv t x)) = lam x
    rw [LieEquiv.symm_apply_apply]
  rw [he] at hrep
  unfold RepresentsCartanCharacter at hrep
  rw [hrep]
  exact R.hasSpecifiedInfinitesimalCharacter_of_component (σ := σ) j.toContinuousLinearMap hj
    hd.2.1 hR hd.1 j.injective hχ

set_option maxHeartbeats 1000000 in
/-- An irreducible admissible Hilbert realization of a generalized central
block has the exact central character defining the block. -/
theorem hasSpecifiedInfinitesimalCharacter_of_equivalent_block (hR : R.IsInnerType)
    (hi : δ.IsIrreducible) (ha : IsAdmissibleLC δ.action R.maximalCompact)
    {X : GKModule.{u,v,w} R} {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (he : (X.generalizedCentralBlock χ hR).IsEquivalent (hilbertGKModule R δ)) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R δ.toFrechet) χ := by
  have hHC := isHarishChandraModuleOf_harishChandra R δ.toFrechet
  have hsc := ((irreducibleAdmissibleCharacters A G R δ.toFrechet hi ha).2 _ _ hHC).1 hR
  obtain ⟨ψ,hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hsc
  let : Nontrivial δ.Space := hi.1
  obtain ⟨x,hx,hne⟩ := (dense_harishChandraSpace R δ.toFrechet).exists_mem_open
    (show IsOpen {x : δ.toFrechet.Space | x ≠ 0} from isOpen_ne) (exists_ne (0 : δ.Space))
  have hn : Nontrivial (hilbertGKModule R δ).Space := nontrivial_of_ne ⟨x,hx⟩ 0
    (fun h => hne (congrArg Subtype.val h))
  obtain ⟨e,he⟩ := he
  have h : ψ = χ := GKModule.character_eq_of_block_quotient he e.surjective hn hψ
  exact h ▸ hψ
end Component

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [MeasurableSpace G] [BorelSpace G] {m : Measure Q.zeroLevi.zeroGroup}
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "t" => C.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ

set_option maxHeartbeats 1400000 in
/-- The wall prescription on the enlarged component gives the stated
infinitesimal character of the full zero Levi. -/
theorem wallLeviSeries_infinitesimalCharacter [Fintype (M ⧸ U)]
    {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v,w} M}
    (hM : Q.zeroLevi.IsInnerType) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hw : C.IsWallLeviSeries hh ht Q hQ m S β lam δ) :
    HasInfinitesimalCharacterOnHarishChandraModule Q.zeroLevi δ.toFrechet
      (C.wallLeviParameterCharacter hh Q hQ lam) := by
  obtain ⟨σ,hσ,π,hπ,_,e,he⟩ := hw
  have hk := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  have hu : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hk⟩, .inl hd⟩
  obtain ⟨j,hj⟩ := δ.exists_embedding_of_finiteIndexModel U π hu.isUnitary e he
  refine ⟨_,_,isHarishChandraModuleOf_harishChandra Q.zeroLevi δ.toFrechet,
    Q.zeroLevi.hasSpecifiedInfinitesimalCharacter_of_connectedDiscreteSeriesParameter
      (h₀ := Q.zeroLevi_zeroGroup_eq_top) (m := m) hM hk hd ⟨σ,hσ,j,?_⟩⟩
  intro g x
  rw [← hπ]
  exact hj _ _

/-- The translated zero Levi module before choosing its Hilbert realization. -/
def wallCoefficientBlock (lam : t →ₗ[ℝ] ℂ) (F : HilbertRepresentation.{v,max u v w} G)
    (σ : HilbertRepresentation.{v,max u v w} M) (hM : Q.zeroLevi.IsInnerType) :
    GKModule.{u,v,max u v w} Q.zeroLevi :=
  (hilbertGKModule Q.zeroLevi σ).translation (Q.splitWeightFactor F 0)
    (C.wallLeviParameterCharacter hh Q hQ lam) hM

set_option maxHeartbeats 1600000 in
/-- For a discrete wall series and a discrete target, the comparison is
entirely determined by the equivalence of the translated coefficient. -/
theorem isWallCoefficientTranslation_iff [Fintype (M ⧸ U)]
    {S : Finset (t →ₗ[ℝ] ℂ)} {β ξ : t →ₗ[ℝ] ℂ} (F : HilbertRepresentation.{v,max u v w} G)
    {σ τ : HilbertRepresentation.{v,max u v w} M} (hM : Q.zeroLevi.IsInnerType)
    (hw : C.IsWallLeviSeries hh ht Q hQ m S β (lam + ξ) σ)
    (hσ : Q.zeroLevi.IsIrreducibleDiscreteSeries σ) (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ) :
    C.IsWallCoefficientTranslation hh Q hQ lam ξ F σ τ hM ↔
      (C.wallCoefficientBlock hh Q hQ lam F σ hM).IsEquivalent (hilbertGKModule Q.zeroLevi τ) := by
  unfold wallCoefficientBlock
  refine ⟨fun h => h.2.2, fun he => ⟨C.wallLeviSeries_infinitesimalCharacter hh ht Q hQ hM hσ hw,
    ⟨_,_,isHarishChandraModuleOf_harishChandra Q.zeroLevi τ.toFrechet, ?_⟩, he⟩⟩
  exact Q.zeroLevi.hasSpecifiedInfinitesimalCharacter_of_equivalent_block hM hτ.1 hτ.2.1 he

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
