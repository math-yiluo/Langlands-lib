import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Representation.Aubert.General.OperatorTransport
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison

/-! # The parabolic functors of the whole cover in the standard Levi family -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open Aubert.General
open GeneralLinear (BlockShape)
open Geometric (blockIndex)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The block parabolic is the whole linear group exactly when the Levi uses every root. -/
theorem kpRootShape_parabolic_eq_top_iff (I : Finset (Fin (r - 1))) :
    (kpRootShape r I).parabolic F = ⊤ ↔ I = Finset.univ := by
  let B := kpRootShape r I
  rw [← Finset.compl_eq_empty_iff, ← kpRootShape_cuts, ← Finset.card_eq_zero]
  change B.parabolic F = ⊤ ↔ B.cuts.card = 0
  rw [B.cuts_card]
  constructor
  · intro h
    have hcard := Fintype.card_le_one_iff_subsingleton.mpr
      (CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top B h)
    rw [Fintype.card_fin] at hcard
    omega
  · intro h
    apply top_unique
    intro x _
    refine (Geometric.mem_parabolic_iff_blockIndex F B x).mpr fun a b hab => ?_
    have ha := (blockIndex B a).isLt
    have hb := (blockIndex B b).isLt
    have hv : (blockIndex B b).val < (blockIndex B a).val := hab
    omega

/-- The inclusion of the covered top Levi identifies it homeomorphically with the whole cover. -/
def kpStandardLeviUnivEquiv :
    letI : TopologicalSpace σ.Extension := D.topology
    kpStandardLevi σ Finset.univ ≃ₜ* σ.Extension :=
  kpWholeLeviEquiv σ D

variable (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (I : Finset (Fin (r - 1)))

/-- The underlying smooth module of genuine normalized Jacquet restriction agrees with
restriction in the standard Levi family after reading the input on the top Levi. -/
def kpAmbientJacquetIso (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedJacquet σ D hn ε (kpRootShape r I)).obj π).obj ≅
      (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpStandardLeviUnivEquiv σ D) π.obj) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let hI := Finset.subset_univ I
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hI
  let e := kpStandardLeviUnivEquiv σ D
  let eM := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hI)
  let hUi := T.closed_U.preimage (continuous_subtype_val (p := (· ∈ kpStandardLevi σ Finset.univ)))
  let A := (jacquetFunctor T.isSemidirectDecomposition T.closed_U).obj π.obj
  have E := GroupTransport.jacquetIsoApp T.isSemidirectDecomposition d e
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) T.closed_U hUi π.obj
  change SmoothRep.pullback eM A ≅ _ at E
  change A ≅ _
  exact (GroupTransport.pullbackPullbackSymmIso eM.symm A).symm ≪≫
    (SmoothRep.pullbackFunctor eM.symm).mapIso E

/-- The underlying smooth module of genuine normalized induction, read on the top Levi,
agrees with normalized induction in the standard Levi family. -/
def kpAmbientInductionIso
    (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε (kpRootShape r I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpStandardLeviUnivEquiv σ D)
        ((kpNormalizedInduction σ D hn ε (kpRootShape r I)).obj τ).obj ≅
      (kpLeviInduction σ D hn (Finset.subset_univ I)).obj τ.obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let hI := Finset.subset_univ I
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hI
  let e := kpStandardLeviUnivEquiv σ D
  let hUi := T.closed_U.preimage (continuous_subtype_val (p := (· ∈ kpStandardLevi σ Finset.univ)))
  have hδ : IsUnimodularModulus T.U T.closed_U :=
    isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
      (kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I)
  exact (SmoothRep.pullbackFunctor e).mapIso
    ((trivialRadicalCharacter T).normalizedInductionIso T.isSemidirectDecomposition rfl hδ τ.obj) ≪≫
      GroupTransport.inductionIsoApp T.isSemidirectDecomposition d e
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) T.closed_U hUi τ.obj

/-- Vanishing of proper radical coinvariants on the ambient group is exactly
cuspidality in the standard Levi family at its top index. -/
theorem isKPQuasicuspidal_iff_isKPStandardCuspidal
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsKPQuasicuspidal σ D hn π.obj.representation ↔
      IsKPStandardCuspidal σ D hn Finset.univ
        (SmoothRep.pullback (kpStandardLeviUnivEquiv σ D) π.obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  have compare (J : Finset (Fin (r - 1))) :
      Subsingleton ((kpLeviJacquet σ D hn (Finset.subset_univ J)).obj
          (SmoothRep.pullback (kpStandardLeviUnivEquiv σ D) π.obj)) ↔
        Subsingleton (Jacquet.Coinvariants π.obj.representation
          (kpParabolicTriple σ D hn (kpRootShape r J)).U) := by
    let T := kpParabolicTriple σ D hn (kpRootShape r J)
    let e := (SmoothRep.equivOfIso (kpAmbientJacquetIso σ D hn ε J π)).toLinearEquiv
    let t := (Jacquet.Localization.trivialEquiv π.obj.representation T.U T.M
      T.normalizes).toLinearEquiv
    let b := e.symm.trans t
    constructor
    · intro h
      let _ := h
      exact b.symm.injective.subsingleton
    · intro h
      let _ := h
      exact b.injective.subsingleton
  constructor
  · intro h J hJ
    exact (compare J).mpr (h _ (mt (kpRootShape_parabolic_eq_top_iff (F := F) J).mp hJ.ne))
  · intro h B hB
    let J := BlockShape.leviRootSubsetEquiv r B
    have hBJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv r B
    have hJ : J ⊂ (Finset.univ : Finset (Fin (r - 1))) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun he => hB (hBJ ▸ (kpRootShape_parabolic_eq_top_iff J).mpr he)⟩
    rw [← hBJ]
    exact (compare J).mp (h J hJ)

end Langlands.KazhdanPatterson
