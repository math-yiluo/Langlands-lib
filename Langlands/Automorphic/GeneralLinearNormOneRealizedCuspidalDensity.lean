import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing
import Langlands.Global.AdelicL2CuspidalDiscreteDecomposition

/-! # Realized cuspidal coefficients on the norm-one quotient of a general linear group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints GeneralLinearGroupPoints
  RestrictionSplitCentre PositiveRealTorus

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Y" => NormOneRationalQuotient F G
local notation "μ₁" => normOneRationalQuotientHaarMeasure F G

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) _
private local instance : IsAffineHom (G).X.hom :=
  GroupScheme.GeneralLinear.isAffineHom_groupScheme (Fin (r + 1)) _
private local instance : LocallyOfFiniteType (G).X.hom :=
  have := (hG).smooth
  inferInstance

/-- Inclusion of the norm-one quotient induces a linear isometry on `L²` by pullback. -/
def canonicalToNormOneL2 : H →ₗᵢ[ℂ] Lp ℂ 2 μ₁ :=
  Lp.compMeasurePreservingₗᵢ ℂ (canonicalNormOneQuotientHomeomorph F G hG)
    (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG)

variable [CompactSpace (AdeleQuotient F)]

/-- Norm-one `L²` classes represented by coefficients of split-centre-trivial cuspidal
operator realizations. -/
def normOneRealizedCuspClasses : Set (Lp ℂ 2 μ₁) :=
  { y | ∃ (S : CuspidalOperatorRealization F r),
      CuspidalPairPoles.IsTrivialOnSplitCentre S ∧ ∃ v : S.Space,
        (y : Y → ℂ) =ᵐ[μ₁] fun q => ContinuousRationalFunctions.evaluate F (r + 1)
          (S.realization.toContinuous v) (adelicHomeomorph F (r + 1) q.out.val) }

/-- A realization whose forms descend to canonical `L²` is trivial on the positive
split centre. -/
theorem isTrivialOnSplitCentre_of_canonicalFormClasses (S : CuspidalOperatorRealization F r)
    (hS : ∀ v : S.Space, ∃ y, IsCanonicalGeneralLinearFormClass F r y
      (S.realization.toContinuous v)) :
    CuspidalPairPoles.IsTrivialOnSplitCentre S := by
  intro a ha v x
  let e := adelicHomeomorph F (r + 1)
  let s := e.symm (AdelicGL.scalar F (r + 1) a)
  obtain ⟨hfin, t, ht, hinf⟩ := ha
  let tUnit : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ (by exact pos_iff_ne_zero.mp ht)
  have ha' : a = PositiveRealIdeles.full F tUnit := by
    apply Units.ext
    apply Prod.ext
    · funext p
      apply (InfinitePlace.Completion.extensionEmbedding p).injective
      rw [hinf p]
      exact (PositiveRealIdeles.extensionEmbedding_full F p tUnit).symm
    · exact hfin
  have hs : s ∈ canonicalSubgroup F G := by
    apply (mem_splitCentre_iff F (r + 1) (Nat.succ_pos r) s).1
    change e (e.symm (AdelicGL.scalar F (r + 1) a)) ∈ AdelicGL.splitCentre F (r + 1)
    rw [e.apply_symm_apply]
    exact ⟨a, ⟨tUnit, ha'.symm⟩, rfl⟩
  obtain ⟨y, h⟩ := hS v
  obtain ⟨f, hf, _⟩ := h
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let Γ := positiveRationalSubgroup F G T i
  have hΓ : s ∈ Γ := by
    change s ∈ imageSubgroup F T G i ⊔ AdelicGroupPoints.rationalSubgroup F G
    rw [← canonicalSubgroup_eq_imageSubgroup]
    exact (le_sup_left : canonicalSubgroup F G ≤ _) hs
  have he (g : AdelicGroupPoints F G) :
      ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v) (e g) =
        f (LeftCosetSpace.mk Γ g) := by
    rw [← hf, GroupSchemeFunctions.evaluate_continuousGeneralLinearEquiv_at_point]
    rfl
  have hmul : e (s * e.symm x) = AdelicGL.scalar F (r + 1) a * x := by
    change e (e.symm (AdelicGL.scalar F (r + 1) a) * e.symm x) = _
    simp only [map_mul, e.apply_symm_apply]
  calc
    _ = f (LeftCosetSpace.mk Γ (s * e.symm x)) := by rw [← hmul, he]
    _ = f (LeftCosetSpace.mk Γ (e.symm x)) :=
      congrArg f (LeftCosetSpace.mk_subgroup_mul Γ ⟨s, hΓ⟩ (e.symm x))
    _ = ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v)
        (e (e.symm x)) := (he (e.symm x)).symm
    _ = _ := congrArg (ContinuousRationalFunctions.evaluate F (r + 1)
      (S.realization.toContinuous v)) (e.apply_symm_apply x)

/-- Every class in the canonical cuspidal subspace restricts to the closed span of
the norm-one classes of realized cuspidal coefficients. -/
def GeneralLinearNormOneRealizedCuspidalDensityStatement : Prop :=
  ∀ y : H, y ∈ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
      parabolicDynamic hG →
    canonicalToNormOneL2 F r y ∈ (Submodule.span ℂ (normOneRealizedCuspClasses F r)).topologicalClosure

theorem generalLinearNormOneRealizedCuspidalDensity :
    GeneralLinearNormOneRealizedCuspidalDensityStatement F r := by
  let L := canonicalToNormOneL2 F r
  let D := (Submodule.span ℂ (normOneRealizedCuspClasses F r)).topologicalClosure
  let C := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG
  have hD : IsClosed (D.comap L.toLinearMap : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  change C ≤ D.comap L.toLinearMap
  obtain ⟨A, hA, _, hspan, _⟩ :=
    canonicalFullAEL2CuspidalDiscreteDecomposition F G parabolicDynamic hG
  rw [show C = (sSup A).topologicalClosure from hspan.symm]
  refine Submodule.topologicalClosure_minimal _ (sSup_le ?_) hD
  intro P hP
  obtain ⟨hPC, hP₀, hPclosed, hPInv, hPmin⟩ := hA P hP
  obtain ⟨S, j, _, hj, hjspan, _⟩ := generalLinearCanonicalCuspidalSummandRealization F r P
    ⟨hPclosed, hP₀, hPInv, hPmin⟩ hPC
  have hS := isTrivialOnSplitCentre_of_canonicalFormClasses F r S
    (fun v => ⟨j v, hj v⟩)
  rw [← hjspan]
  refine Submodule.topologicalClosure_minimal _ ?_ hD
  rintro _ ⟨v, rfl⟩
  change L (j v) ∈ D
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S, hS, v, ?_⟩)
  exact (Lp.coeFn_compMeasurePreserving (j v)
    (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG)).trans
      ((coe_canonicalNormOneQuotientHomeomorph F G hG).symm ▸
        normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass (hj v))

end Langlands.Automorphic.DiscreteHeckeIsolation
