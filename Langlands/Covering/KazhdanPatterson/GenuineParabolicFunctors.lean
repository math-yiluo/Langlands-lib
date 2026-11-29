import Langlands.Covering.KazhdanPatterson.CoverParabolic
import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Analysis.Local.SiegelSetMeasure
import Langlands.Group.GL.LocalFieldTopology

/-! # Normalized parabolic functors on genuine smooth representations -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.ClosedSemidirect

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The trivial character used for ordinary parabolic induction and Jacquet modules. -/
def trivialRadicalCharacter (T : Triple G) : Character T where
  theta := 1
  locallyConstant := IsLocallyConstant.const (1 : ℂ)
  invariant _ _ := rfl

end Langlands.ClosedSemidirect

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (Triple Character trivialRadicalCharacter)

universe uA uG uV uF

section CentralScalars

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G]
  (T : Triple G) (ι : A →* G) (ε : FaithfulCoefficientCharacter A)
  (hM : ∀ a, ι a ∈ T.M) (hc : ∀ a, ι a ∈ Subgroup.center G)

local notation "ιM" => (MonoidHom.codRestrict ι T.M hM)

section Induction

variable [IsTopologicalGroup G]

include hc in
private theorem halfModulus_coefficient (a : A) : T.halfModulus (ιM a) = 1 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hm : T.modulus (ιM a) = 1 :=
    SiegelSetMeasure.closedNormalizerCharacter_eq_one_of_commute T.closed_U
      ⟨ι a, T.normalizes (hM a)⟩ (fun g _ => (Subgroup.mem_center_iff.mp (hc a) g).symm)
  apply Units.ext
  rw [T.halfModulus_apply, hm]
  simp

include hc in
/-- Normalized induction preserves the fixed scalar action of the central coefficients. -/
theorem normalizedInduction_preserves_genuine (χ : Character T)
    (V : SmoothRep.{0, uG, uV} ℂ T.M) (hV : genuineSmoothProperty ιM ε V) :
    genuineSmoothProperty ι ε (χ.normalizedInductionFunctor.obj V) := by
  intro a f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change χ.eval T.halfModulus V.representation
      ((χ.normalizedInductionFunctor.obj V).representation (ι a) f) x =
    (ε.val a : ℂ) • χ.eval T.halfModulus V.representation f x
  rw [χ.normalizedInductionFunctor_obj_apply, Subgroup.mem_center_iff.mp (hc a) x]
  have h := χ.normalizedInductionFunctor_covariant_P V f (T.sectionM (ιM a)) x
  rw [χ.inflation_sectionM, T.projection_sectionM, halfModulus_coefficient T ι hM hc a] at h
  simpa only [show (T.sectionM (ιM a) : G) = ι a from rfl,
    Units.val_one, mul_one, one_smul, hV a] using h

/-- The normalized parabolic functor on the two genuine categories. -/
def genuineNormalizedInduction (χ : Character T) :
    GenuineSmoothRep.{uA, uG, uV} ιM ε ⥤ GenuineSmoothRep.{uA, uG, max uG uV} ι ε :=
  (genuineSmoothProperty ι ε).lift
    ((genuineSmoothProperty ιM ε).ι ⋙ χ.normalizedInductionFunctor)
    (fun V => normalizedInduction_preserves_genuine T ι ε hM hc χ V.obj V.property)

end Induction

section Coinvariants

variable [NonarchimedeanGroup G]

include hc in
/-- The quotient and the inverse half modulus preserve the genuine scalar action. -/
theorem normalizedLocalization_preserves_genuine (χ : Character T)
    (V : SmoothRep.{0, uG, uV} ℂ G) (hV : genuineSmoothProperty ι ε V) :
    genuineSmoothProperty ιM ε (χ.normalizedLocalizationFunctor.obj V) := by
  intro a w
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective V.representation T.U χ.theta w
  have hm : T.inverseHalfModulus (ιM a) = 1 := by
    rw [T.inverseHalfModulus_eq_inv, MonoidHom.inv_apply, halfModulus_coefficient T ι hM hc, inv_one]
  rw [χ.normalizedLocalizationFunctor_obj_apply, hm, Units.val_one, one_smul]
  change Jacquet.Localization.mk V.representation T.U χ.theta (V.representation (ι a) v) = _
  rw [hV a, map_smul]
  rfl

/-- Normalized radical coinvariants on the genuine categories. -/
def genuineNormalizedLocalization (χ : Character T) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uG, uV} ιM ε :=
  (genuineSmoothProperty ιM ε).lift
    ((genuineSmoothProperty ι ε).ι ⋙ χ.normalizedLocalizationFunctor)
    (fun V => normalizedLocalization_preserves_genuine T ι ε hM hc χ V.obj V.property)

end Coinvariants
end CentralScalars

namespace LocalSplitData

variable {G E : Type*} [Group G] [Group E] [TopologicalSpace G] [NonarchimedeanGroup G]
  {q : E →* G}

/-- An open splitting transports the nonarchimedean group basis to the total group. -/
theorem nonarchimedeanGroup (D : LocalSplitData q) : @NonarchimedeanGroup E _ D.topology := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  let : NonarchimedeanGroup D.base := subgroupNonarchimedean D.base.toSubgroup
  exact NonarchimedeanGroup.nonarchimedean_of_emb D.lift D.isOpenEmbedding_lift

end LocalSplitData

section Cover

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- The covered standard parabolic attached to the cocycle and the local group topology. -/
def kpParabolicTriple : @Triple σ.Extension _ D.topology := by
  let : T2Space F := LocalFieldTopology.t2Space F
  exact blockCoverParabolicTriple B D n hn (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))

/-- Normalized smooth induction from the actual genuine Levi preimage. -/
def kpNormalizedInduction :
    KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B ⥤
      KPGenuineSmoothRep.{max uF uV, uF} σ D.topology ε := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  exact genuineNormalizedInduction T (inl σ) ε (fun a => (leviCoefficientInclusion σ B a).property)
    σ.inl_mem_center (trivialRadicalCharacter T)

/-- The normalized Jacquet module for the canonically split standard radical. -/
def kpNormalizedJacquet :
    KPGenuineSmoothRep.{uV, uF} σ D.topology ε ⥤ KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  exact genuineNormalizedLocalization T (inl σ) ε (fun a => (leviCoefficientInclusion σ B a).property)
    σ.inl_mem_center (trivialRadicalCharacter T)

end Cover
end Langlands.KazhdanPatterson
