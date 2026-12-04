import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Covering.KazhdanPatterson.CoverAmbientParabolicComparison
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-! # Borel Jacquet modules detect nonzero quotients of genuine principal series -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The standard block shape with no simple roots in its Levi is the shape of `r` blocks of
size one. -/
theorem kpRootShape_empty (r : ℕ) : kpRootShape r ∅ = BlockShape.singletons r := by
  have h : BlockShape.leviRootSubsetEquiv r (BlockShape.singletons r) = ∅ := by
    change (BlockShape.singletons r).cutsᶜ = ∅
    rw [Finset.compl_eq_empty_iff]
    apply Finset.eq_univ_of_card
    rw [BlockShape.cuts_card, Fintype.card_fin]
  calc kpRootShape r ∅
      = kpRootShape r (BlockShape.leviRootSubsetEquiv r (BlockShape.singletons r)) := by rw [h]
    _ = BlockShape.singletons r := kpRootShape_leviRootSubsetEquiv r _

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A genuine quotient of a representation normalized-induced from the covered torus vanishes
when its normalized Jacquet module for the covered Borel subgroup vanishes. The block shape `B`
is any shape equal to the root shape of the empty root set. -/
theorem subsingleton_of_torusInduction_quotient {B : BlockShape r} (hB : kpRootShape r ∅ = B)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (f : (kpNormalizedInduction.{u, u} σ D hn ε B).obj τ ⟶ Y)
    (hf : letI : TopologicalSpace σ.Extension := D.topology
      Function.Surjective (SmoothRep.hom f.hom))
    (hJ : Subsingleton ((kpNormalizedJacquet.{u, u} σ D hn ε B).obj Y).obj) :
    Subsingleton Y.obj := by
  subst hB
  let : TopologicalSpace σ.Extension := D.topology
  by_contra hne
  have hY : Nontrivial Y.obj := not_subsingleton_iff_nontrivial.mp hne
  let e := kpStandardLeviUnivEquiv σ D
  let X := SmoothRep.pullback e Y.obj
  let A := τ.obj
  have hA : IsKPStandardCuspidal σ D hn ∅ A := fun J hJ =>
    absurd hJ (Finset.not_ssubset_empty J)
  have hsize : ∀ i, (kpRootShape r ∅).size i = 1 := by
    rw [kpRootShape_empty]
    intro i
    rfl
  have hq : SmoothRep.IsQuotient X
      (SmoothRep.pullback e ((kpNormalizedInduction.{u, u} σ D hn ε (kpRootShape r ∅)).obj τ).obj) :=
    ⟨(SmoothRep.pullbackFunctor e).map f.hom, hf⟩
  have hX : SmoothRep.IsSubquotient X
      ((kpLeviJacquet σ D hn (Finset.subset_univ Finset.univ)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ ∅)).obj A)) :=
    (hq.isSubquotient.of_iso_right (kpAmbientInductionIso σ D hn ε ∅ τ)).of_iso_right
      (kpLeviJacquet_identityIso σ D hn Finset.univ _).symm
  have hXne : Nontrivial X := hY
  obtain ⟨_, hXJ⟩ := kpUniformJacquet_detects_nontrivial σ D hn (d := 1)
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages ∅ Finset.univ Finset.univ
    (Finset.subset_univ ∅) (Finset.subset_univ Finset.univ) Nat.one_pos hsize A hA X hX hXne
  have hsub : Subsingleton ((kpLeviJacquet σ D hn (Finset.subset_univ ∅)).obj X) :=
    (SmoothRep.equivOfIso (kpAmbientJacquetIso σ D hn ε ∅ Y)).toLinearEquiv.symm.injective.subsingleton
  exact not_nontrivial_iff_subsingleton.mpr hsub hXJ

/-- Kazhdan–Patterson's use of Bernstein–Zelevinsky 2.4 in the proof of Corollary I.2.8: a genuine
quotient of a genuine principal series with zero normalized Jacquet module for the covered Borel
subgroup is zero. -/
theorem kpPrincipalSeriesQuotientJacquet : KPPrincipalSeriesQuotientJacquetStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε Ω hΩ ω' hΩι _ hω Y f hf hJ
  exact subsingleton_of_torusInduction_quotient σ D hn ε (kpRootShape_empty r)
    (genuineTorusInduction σ D ε Ω hΩι ω' hω) Y f hf hJ

end Langlands.KazhdanPatterson
