import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences

/-! # Comparison of normalized functors for a covered parabolic in the whole cover -/

noncomputable section

open CategoryTheory

namespace Langlands.ClosedSemidirect.Triple

open Aubert.General

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] (T : Triple G)

/-- The projections given by the two semidirect-decomposition interfaces agree. -/
theorem semidirectProjection_eq (p : T.P) :
    T.isSemidirectDecomposition.projection p = T.projection p := by
  obtain ⟨⟨u, m⟩, rfl⟩ := T.combine_bijective.surjective p
  rw [T.projection_combine, T.isSemidirectDecomposition.projection_eq_iff, T.combine_val]
  have h := (Subgroup.le_normalizer_iff.mp T.normalizes) (m : G)⁻¹ (T.M.inv_mem m.2) (u : G) u.2
  simpa only [inv_inv, mul_assoc] using h

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The two normalized inductions with trivial radical character have the same inducing
representation when the radical is unimodular. -/
def trivialRadicalNormalizedInductionIso (hδ : IsUnimodularModulus T.U T.closed_U)
    (A : SmoothRep.{0, uG, uV} ℂ T.M) :
    ((trivialRadicalCharacter T).normalizedInductionFunctor.obj A) ≅
      (normalizedInductionFunctor T.isSemidirectDecomposition T.closed_U).obj A := by
  let θ := trivialRadicalCharacter T
  have hρ : θ.inducingRepresentation A.representation =
      inducingRepresentation T.isSemidirectDecomposition T.closed_U A := by
    apply MonoidHom.ext
    intro p
    apply LinearMap.ext
    intro v
    rw [Character.covariance_apply]
    change ((θ.inflation p : ℂ) * (T.halfModulus (T.projection p) : ℂ)) •
        A.representation (T.projection p) v =
      (HaarModulus.closedHalfCharacter T.U T.closed_U T.P
          T.isSemidirectDecomposition.le_normalizer p : ℂ) •
        A.representation (T.isSemidirectDecomposition.projection p) v
    rw [closedHalfCharacter_eq_comp_projection T.isSemidirectDecomposition T.closed_U hδ,
      MonoidHom.comp_apply, T.semidirectProjection_eq]
    change (1 * (T.halfModulus (T.projection p) : ℂ)) • A.representation (T.projection p) v = _
    rw [one_mul]
    rfl
  exact SmoothRep.mkIso (Induction.smoothInducedEquiv T.P (equivOfRepresentationEq hρ))

end Langlands.ClosedSemidirect.Triple

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe uF uV

section WholeLevi

variable {F : Type uF} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The covered standard Levi indexed by all simple roots is the entire cover. -/
theorem kpStandardLevi_univ : kpStandardLevi σ Finset.univ = ⊤ := by
  have hcuts : (kpRootShape r Finset.univ).cuts = ∅ := by
    rw [kpRootShape_cuts, Finset.compl_univ]
  apply top_unique
  intro x _
  rw [mem_kpStandardLevi, mem_leviSubgroup_iff_blockIndex]
  intro a b hab
  exfalso
  apply hab
  rw [Geometric.blockIndex_eq_iff_cut_sides, hcuts]
  simp

/-- The projection from the whole covered standard Levi to the cover is a continuous group
isomorphism. -/
def kpWholeLeviEquiv [TopologicalSpace F] [IsTopologicalGroup (GeneralLinear r F)]
    (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    kpStandardLevi σ Finset.univ ≃ₜ* σ.Extension := by
  letI : TopologicalSpace σ.Extension := D.topology
  have hmem (x : σ.Extension) : x ∈ kpStandardLevi σ Finset.univ :=
    (kpStandardLevi_univ σ).ge (Subgroup.mem_top x)
  exact
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmem x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }

end WholeLevi

section Comparison

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (I : Finset (Fin (r - 1)))

/-- The genuine normalized induction, with its scalar-action certificate forgotten, agrees
with induction from the same standard Levi to the whole covered group. -/
def kpNormalizedInductionWholeLeviIso
    (A : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε (kpRootShape r I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpWholeLeviEquiv σ D)
        ((kpNormalizedInduction σ D hn ε (kpRootShape r I)).obj A).obj ≅
      (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A.obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let h := kpStandard_isSemidirectDecomposition σ D hn I
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I)
  let e := kpWholeLeviEquiv σ D
  have hδ : IsUnimodularModulus T.U T.closed_U :=
    isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
      (kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I)
  exact (SmoothRep.pullbackFunctor e).mapIso (T.trivialRadicalNormalizedInductionIso hδ A.obj) ≪≫
    GroupTransport.inductionIsoApp h h' e (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) T.closed_U (T.closed_U.preimage continuous_subtype_val) A.obj

/-- The genuine normalized Jacquet module has the same normalized action as restriction
from the whole covered group in the standard Levi family. -/
def kpNormalizedJacquetWholeLeviIso
    (A : KPGenuineSmoothRep.{uV, uF} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedJacquet σ D hn ε (kpRootShape r I)).obj A).obj ≅
      (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) A.obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let h := kpStandard_isSemidirectDecomposition σ D hn I
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I)
  let e := kpWholeLeviEquiv σ D
  let eM := subgroupOfContinuousEquiv (kpStandardLevi_mono σ (Finset.subset_univ I))
  let J := (jacquetFunctor h T.closed_U).obj A.obj
  exact (SmoothRep.pullbackSymmIso eM J).symm ≪≫
    (SmoothRep.pullbackFunctor eM.symm).mapIso
      (GroupTransport.jacquetIsoApp h h' e (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        T.closed_U (T.closed_U.preimage continuous_subtype_val) A.obj)

/-- Identify the two covered Levi subgroups attached to matching root and block data. -/
def kpShapeLeviEquiv {B : BlockShape r} (hB : kpRootShape r I = B) :
    letI : TopologicalSpace σ.Extension := D.topology
    kpStandardLevi σ I ≃ₜ* leviPreimage B σ := by
  letI : TopologicalSpace σ.Extension := D.topology
  subst B
  exact ContinuousMulEquiv.refl _

/-- The whole-cover induction comparison for a supplied block shape. -/
def kpNormalizedInductionShapeIso {B : BlockShape r} (hB : kpRootShape r I = B)
    (A : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpWholeLeviEquiv σ D) ((kpNormalizedInduction σ D hn ε B).obj A).obj ≅
      (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) A.obj) := by
  subst B
  exact kpNormalizedInductionWholeLeviIso σ D hn ε I A

/-- The whole-cover Jacquet comparison for a supplied block shape. -/
def kpNormalizedJacquetShapeIso {B : BlockShape r} (hB : kpRootShape r I = B)
    (A : KPGenuineSmoothRep.{uV, uF} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) ((kpNormalizedJacquet σ D hn ε B).obj A).obj ≅
      (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) A.obj) := by
  subst B
  exact kpNormalizedJacquetWholeLeviIso σ D hn ε I A

end Comparison

end Langlands.KazhdanPatterson
