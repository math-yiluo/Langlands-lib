import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily

/-! # The Jacquet module of the opposite induction as a standard Levi Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction along the standard parabolic of a block shape `B'` with
`kpRootShape r I = B'`, applied to a conjugate representation, is induction from `M̃_I` in the
standard Levi family. -/
def kpParabolicInductionConjugationShapeIso {I : Finset (Fin (r - 1))} {B' : BlockShape r}
    (hI : kpRootShape r I = B') (C : BlockShape r) (w : σ.Extension)
    (h : ∀ x : σ.Extension, x ∈ leviPreimage B' σ ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ leviPreimage C σ)
    (hc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ leviPreimage C σ)
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (leviPreimage C σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    SmoothRep.pullback (kpWholeLeviEquiv σ D)
        ((normalizedInductionFunctor.{u, u}
          (kpParabolicTriple σ D hn B').isSemidirectDecomposition
          (kpParabolicTriple σ D hn B').closed_U).obj ((conjugationFunctor w⁻¹ h).obj A)) ≅
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
        ((conjugationFunctor w⁻¹ hc).obj A) := by
  subst hI
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let h₁ := kpStandard_isSemidirectDecomposition σ D hn I
  let h₂ := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I)
  exact GroupTransport.inductionIsoApp h₁ h₂ (kpWholeLeviEquiv σ D) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) T.closed_U
    (T.closed_U.preimage continuous_subtype_val) ((conjugationFunctor w⁻¹ hc).obj A)

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Let `I, J` be root subsets whose block shapes are reverse to each other and let `w` lift
the block-reversal matrix of the shape of `J`. The normalized Jacquet module along the
standard parabolic of `J` of the normalized induction of `τ` along the opposite parabolic of
`J` is the Jacquet module `r^G_J (i^G_I (ʷ⁻¹τ))` in the standard Levi family, where
`(ʷ⁻¹τ)(x) = τ(w x w⁻¹)`. -/
def kpOppositeJacquetLeviIso (I J : Finset (Fin (r - 1)))
    (hI : kpRootShape r I = (kpRootShape r J).reverse) (w : σ.Extension)
    (hw : projection σ w = (kpRootShape r J).reverseMatrix F)
    (hc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi σ J)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (kpRootShape r J)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedJacquet σ D hn ε (kpRootShape r J)).obj
        ((kpOppositeNormalizedInduction σ D hn ε (kpRootShape r J)).obj τ)).obj ≅
      (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj
        ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
          ((conjugationFunctor w⁻¹ hc).obj τ.obj)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let B := kpRootShape r J
  let T := kpOppositeParabolicTriple σ D hn B
  let R := kpParabolicTriple σ D hn B.reverse
  let Q := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ D hn B w hw)
  let eT : Q.obj ≅ (normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition
      T.closed_U).obj τ.obj := T.trivialRadicalNormalizedInductionIso hδT τ.obj
  let eR := inductionConjugationIsoApp T.isSemidirectDecomposition R.isSemidirectDecomposition
    w⁻¹ (kpParabolic_reversal_conjugation σ D hn B w hw) (kpLevi_reversal_conjugation B σ w hw)
    (kpRadical_reversal_conjugation σ D hn B w hw) T.closed_U R.closed_U τ.obj
  exact kpNormalizedJacquetWholeLeviIso σ D hn ε J Q ≪≫
    (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).mapIso
      ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv σ D)).mapIso (eT ≪≫ eR) ≪≫
        kpParabolicInductionConjugationShapeIso σ D hn hI B w
          (kpLevi_reversal_conjugation B σ w hw) hc τ.obj)

end Langlands.KazhdanPatterson
