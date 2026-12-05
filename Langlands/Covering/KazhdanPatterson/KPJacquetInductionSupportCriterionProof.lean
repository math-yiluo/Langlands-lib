import Langlands.Covering.KazhdanPatterson.KPConjugateJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionStatement
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness

/-! # The support criterion for multiplicity one in Jacquet modules of products

Proof of `KPJacquetInductionSupportCriterionStatement`: if every support matrix of a family `π`
is diagonal, the metaplectic tensor product `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` occurs once in `r_B(i_B(τ))`
and once in `r_B(ī_B(τ))`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

section Reversal

variable {r : ℕ}

/-- The block reversal permutation is a minimal representative for the reversed shape and the
original shape. -/
theorem isMinimalRepresentative_reverse_reversePermutation (B : BlockShape r) :
    IsMinimalRepresentative B.reverse B B.reversePermutation := by
  refine ⟨fun i a b hab => ?_, fun j a b hab => ?_⟩
  · exact (B.reversePermutation_index i a).trans_lt
      ((Geometric.index_strictMono B i.rev hab).trans_eq (B.reversePermutation_index i b).symm)
  · obtain ⟨i, rfl⟩ : ∃ i, i.rev = j := ⟨j.rev, Fin.rev_rev j⟩
    exact (B.reversePermutation_symm_index i a).trans_lt
      ((Geometric.index_strictMono B.reverse i hab).trans_eq
        (B.reversePermutation_symm_index i b).symm)

end Reversal

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction from the covered Levi of a block shape to the whole cover, read in the
standard Levi family. -/
def kpParabolicInductionWholeLeviIso (J : Finset (Fin (r - 1))) {C : BlockShape r}
    (hC : kpRootShape r J = C)
    (Z : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (leviPreimage C σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    SmoothRep.pullback (kpWholeLeviEquiv σ D)
        ((normalizedInductionFunctor.{u, u} (kpParabolicTriple σ D hn C).isSemidirectDecomposition
          (kpParabolicTriple σ D hn C).closed_U).obj Z) ≅
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ J)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D J hC) Z) := by
  letI : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  subst hC
  let T := kpParabolicTriple σ D hn (kpRootShape r J)
  let h := kpStandard_isSemidirectDecomposition σ D hn J
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ J)
  let e := kpWholeLeviEquiv σ D
  exact GroupTransport.inductionIsoApp h h' e (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) T.closed_U (T.closed_U.preimage continuous_subtype_val) Z ≪≫
    (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ J)).mapIso
      (CuspidalSupport.smoothRepPullbackReflIso Z).symm

/-- Reading a conjugate on the covered standard Levi of a matching root set. -/
def pullbackShapeConjugationIso {J J' : Finset (Fin (r - 1))} {C' : BlockShape r}
    (hC' : kpRootShape r J' = C') (g : σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage C' σ ↔ g⁻¹ * x * g ∈ kpStandardLevi σ J)
    (hg' : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ J)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)) :
    letI := D.topology
    SmoothRep.pullback (kpShapeLeviEquiv σ D J' hC') ((conjugationFunctor g hg).obj ρ) ≅
      (conjugationFunctor g hg').obj ρ := by
  letI : TopologicalSpace σ.Extension := D.topology
  subst hC'
  exact SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) fun _ => rfl)

end Cover

set_option maxHeartbeats 16000000 in
/-- **The support criterion** (Kaplan, Lapid and Zou, Proposition 5.7 and the coordinate version
after it). If every support matrix of a family `π` of irreducible genuine representations is
diagonal, then their metaplectic tensor product `τ` occurs with Jordan–Hölder multiplicity one in
`r_B(i_B(τ))` and in `r_B(ī_B(τ))`. -/
theorem kpJacquetInductionSupportCriterion : KPJacquetInductionSupportCriterionStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB π hπ m ω τ hτ hdiag
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  have hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹ := hilbertParameter_skew hζ hH
  have hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ mC : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, mC.cochain g = 1 :=
    fun s C hs => ⟨kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hs C, fun _ => rfl⟩
  obtain ⟨I, rfl⟩ : ∃ I, kpRootShape r I = B := ⟨_, kpRootShape_leviRootSubsetEquiv r B⟩
  constructor
  · -- The standard parabolic.
    have h := hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_of_diagonal hn K H c D ε
      hA hmd hB π hπ m ω τ hτ hdiag
    let Y := (kpNormalizedInduction (G r) (D r) hn ε (kpRootShape r I)).obj τ
    let e : ((kpNormalizedJacquet (G r) (D r) hn ε (kpRootShape r I)).obj Y).obj ≅
        (kpLeviJacquet.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj
          ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj τ.obj) :=
      kpNormalizedJacquetWholeLeviIso (G r) (D r) hn ε I Y ≪≫
        (kpLeviJacquet.{u, u} (G r) (D r) hn (Finset.subset_univ I)).mapIso
          (kpNormalizedInductionWholeLeviIso (G r) (D r) hn ε I τ)
    exact (equivJordanHolderMultiplicityTransport ℂ _ _ _ _ _ (SmoothRep.equivOfIso e.symm)
      (Representation.Equiv.refl _) 1).mp h
  · -- The opposite parabolic, through the reversal of the blocks.
    let Irev := BlockShape.leviRootSubsetEquiv r (kpRootShape r I).reverse
    have hIrev : kpRootShape r Irev = (kpRootShape r I).reverse :=
      kpRootShape_leviRootSubsetEquiv r _
    let : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    let : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    let : LocallyCompactSpace (G r).Extension := (D r).locallyCompactSpace
    let : NonarchimedeanGroup (G r).Extension := (D r).nonarchimedeanGroup
    obtain ⟨w, hw⟩ := projection_surjective (G r) ((kpRootShape r I).reverseMatrix F)
    let T := kpOppositeParabolicTriple (G r) (D r) hn (kpRootShape r I)
    let R := kpParabolicTriple (G r) (D r) hn (kpRootShape r I).reverse
    let Q := (kpOppositeNormalizedInduction (G r) (D r) hn ε (kpRootShape r I)).obj τ
    have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
      (kpOppositeParabolic_radical_isLimitOfCompactSubgroups (G r) (D r) hn (kpRootShape r I) w hw)
    let eT : Q.obj ≅ (normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition
        T.closed_U).obj τ.obj := T.trivialRadicalNormalizedInductionIso hδT τ.obj
    have hrev := kpLevi_reversal_conjugation (kpRootShape r I) (G r) w hw
    let eR := inductionConjugationIsoApp T.isSemidirectDecomposition R.isSemidirectDecomposition
      w⁻¹ (kpParabolic_reversal_conjugation (G r) (D r) hn (kpRootShape r I) w hw) hrev
      (kpRadical_reversal_conjugation (G r) (D r) hn (kpRootShape r I) w hw) T.closed_U R.closed_U
      τ.obj
    have hwA : ∀ x : (G r).Extension,
        x ∈ kpStandardLevi (G r) Irev ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi (G r) I := by
      intro x
      change x ∈ leviPreimage (kpRootShape r Irev) (G r) ↔ _
      rw [hIrev]
      exact hrev x
    let eS := pullbackShapeConjugationIso (G r) (D r) hIrev w⁻¹ hrev hwA τ.obj
    let eP := kpParabolicInductionWholeLeviIso (G r) (D r) hn Irev hIrev
      ((conjugationFunctor w⁻¹ hrev).obj τ.obj)
    let e : ((kpNormalizedJacquet (G r) (D r) hn ε (kpRootShape r I)).obj Q).obj ≅
        (kpLeviJacquet.{u, u} (G r) (D r) hn (Finset.subset_univ I)).obj
          ((kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ Irev)).obj
            ((conjugationFunctor w⁻¹ hwA).obj τ.obj)) :=
      kpNormalizedJacquetWholeLeviIso (G r) (D r) hn ε I Q ≪≫
        (kpLeviJacquet.{u, u} (G r) (D r) hn (Finset.subset_univ I)).mapIso
          ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv (G r) (D r))).mapIso (eT ≪≫ eR) ≪≫ eP ≪≫
            (kpLeviInduction.{u, u} (G r) (D r) hn (Finset.subset_univ Irev)).mapIso eS)
    have hw₀ : IsMinimalRepresentative (kpRootShape r Irev) (kpRootShape r I)
        (kpRootShape r I).reversePermutation := by
      rw [hIrev]
      exact isMinimalRepresentative_reverse_reversePermutation (kpRootShape r I)
    have h := hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_conj_of_diagonal hn K H c
      D ε hA hmd hB π hπ m ω τ hτ hdiag hw₀ w hw hwA
    exact (equivJordanHolderMultiplicityTransport ℂ _ _ _ _ _ (SmoothRep.equivOfIso e.symm)
      (Representation.Equiv.refl _) 1).mp h

end Langlands.KazhdanPatterson
