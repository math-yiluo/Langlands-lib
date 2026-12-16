import Langlands.Covering.KazhdanPatterson.KPRankTwoUnitaryTerms
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTermProof
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "H" => AdelicGroupPoints F G
open scoped Classical
open StandardParabolicFamily StandardParabolicFamily.StandardBruhatConstantTermData
variable (fam : StandardParabolicFamily F G) (I : Langlands.Global.StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
local notation "Λ" => ComplexCharacterParameter F (fam.P I)

/-- Pointwise meromorphic continuation of a single minimal Eisenstein series,
regular on the entire imaginary axis. -/
def MinimalContinuation (v : H → ℂ) (E : Λ → H → ℂ) : Prop :=
  I.val = ∅ ∧ ∃ D : Set Λ, range (imaginaryParameter F (fam.P I)) ⊆ D ∧
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) ∧
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
variable {fam I hK r hA hT} {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hs : SmoothOfRelativeDimension d G.X.hom}

theorem MinimalContinuation.unitaryTerms {v : H → ℂ} {E : Λ → H → ℂ}
    (h : MinimalContinuation fam I hK r hA hT v E)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hk : IsMaximalCompactSubgroup F G K)
    (hKM : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    (hr : IsClosedSubgroup rho)
    (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs
      (adelicDifferentialCommutator_of_smooth F G hs) (fam.p I) (fam.iU I) (fam.l I) v)
    (x : RealCharacterParameter F (fam.P I)) :
    UnitaryTerms fam (E (imaginaryParameter F (fam.P I) x)) := by
  obtain ⟨hI, DE, him, he, hreg⟩ := h
  intro J
  obtain ⟨b⟩ := fam.nonempty_standardBruhatConstantTermData I J
  have hfull (w : b.Index) : b.sourceIndex w = I := by
    apply le_antisymm (b.sourceIndex_le w)
    change I.val ⊆ _
    rw [hI]
    exact empty_subset _
  obtain ⟨term, D, hD, ht, ⟨Rt, hRt⟩, ha⟩ := eisensteinFullSourceBruhatContinuation F G fam I J b
    K hK hKmin hk hKM rho hs hr v hv r hA hT
  obtain ⟨DC, hC, hct, -⟩ := eisensteinImaginaryConstantTerm F G fam I J K hK hk hKM rho hs hr v hv
    r hA hT E DE him he hreg
  obtain ⟨Re, hRe⟩ := hreg
  obtain ⟨Rb, hRb⟩ := standardBruhatConstantTerm b hK hKmin r hA hT rho hs hk hr v hv.1
  let z := imaginaryParameter F (fam.P I) x
  have hz : z ∈ D := hD ⟨x, rfl⟩
  have hfin : FiniteDimensional ℂ Λ := (he 1).1
  have heq : fam.constantTerm J (E z) = ∑ w, term w z := by
    funext g
    rw [Finset.sum_apply]
    have hm : IsMeromorphicInCoordinatesOn (fun lam => ∑ w, term w lam g) D ∨
        IsMeromorphicInCoordinatesOn (fun lam => ∑ w, term w lam g) univ := by
      by_cases hw : Nonempty b.FullSourceIndex
      · exact Or.inl (UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ
          (ht hw.some g).isOpenDenseInCoordinates (fun w _ => ht w g))
      · exact Or.inr (UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ
          isOpenDenseInCoordinates_univ (fun w _ => (hw ⟨w⟩).elim))
    have heq' (lam) (hl : r.IsRegularParameter hA hT (max (max Re Rb) Rt) lam) :
        fam.constantTerm J (E lam) g = ∑ w, term w lam g := by
      have hreg' (R : ℝ) (hR : R ≤ max (max Re Rb) Rt) : r.IsRegularParameter hA hT R lam :=
        fun α hα => hR.trans_lt (hl α hα)
      rw [hRe lam (hreg' _ (le_max_of_le_left (le_max_left _ _))),
        (hRb lam (hreg' _ (le_max_of_le_left (le_max_right _ _)))).2.2, Finset.sum_apply]
      simp_rw [hRt lam (hreg' _ (le_max_right _ _))]
      exact Finset.sum_subtype (p := fun w : b.Index => b.sourceIndex w = I) Finset.univ
        (by simp [hfull]) (fun w => b.summand hKmin w v lam g)
    rcases hm with hm | hm
    · exact r.eqOn_of_regularParameter hA hT fam.connectedReductive (hct g) hm _ heq'
        ⟨hC ⟨x, rfl⟩, hz⟩
    · exact r.eqOn_of_regularParameter hA hT fam.connectedReductive (hct g) hm _ heq'
        ⟨hC ⟨x, rfl⟩, mem_univ _⟩
  obtain ⟨s, c, -, hc, hu⟩ := b.exists_unitaryExponentDecomposition_fullSource_of_continuation
    hKmin hv.1.2.1.1 hv.1.1 hv.2.1 r hA hT term D ht Rt hRt hs rho x hz (ha x)
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun j => (e j).val, fun j => c (e j).val,
    fun j => hu _ (e j).property, fun j => hc.exponent _ (e j).property, ?_⟩
  rw [heq, hc.sum_eq, ← Finset.sum_attach]
  exact (e.sum_comp (fun w : s => c w.val)).symm

end Langlands.KazhdanPatterson.RankTwoMoments
