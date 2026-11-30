import Langlands.TraceFormula.NormTrivialDeterminantTrace
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalSpectralDeterminantTwist
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.BaseChange.Norm
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelicFunctoriality.NormReduction
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Representation.Twist.SubquotientProof

/-! # Local traces under norm-trivial determinant twists -/

noncomputable section

namespace Langlands.Automorphic.Unramified

open Global Global.AdelicFunctoriality Automorphic HarmonicAnalysis BaseChange MeasureTheory
open scoped TensorProduct NumberField FiniteExtension

universe uF uE uV uW

variable {K : Type uF} {L : Type uE} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]

local instance normTwistRationalGroup (n : ℕ) : AddCommGroup (RationalInvariantFunctions K n) :=
  Submodule.addCommGroup _
local instance normTwistContinuousGroup (n : ℕ) : AddCommGroup (ContinuousRationalFunctions K n) :=
  Submodule.addCommGroup _
local instance normTwistSmoothGroup (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions K n) :=
  Submodule.addCommGroup _
local instance normTwistFormsGroup (n : ℕ) : AddCommGroup (AutomorphicForms K n) :=
  Submodule.addCommGroup _
local instance normTwistLocalGroup {n : ℕ} {v : FinitePlace K} (A : LocalRealization K n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient K)]

set_option backward.isDefEq.respectTransparency false in
/-- Transport the canonical twist presentation to the given representative, then compare
its irreducible local component with the supplied one. -/
private theorem nonempty_localComponent_equiv_of_determinantTwist
    {r : ℕ} {S T : CuspidalOperatorRealization K r}
    (D : CuspidalSpectralPresentation.{uF, uV} S) (P : CuspidalSpectralPresentation.{uF, uW} T)
    (χ : HeckeCharacter K) (hT : S.IsFiniteOrderDeterminantTwist χ T) (v : FinitePlace K)
    (hD : (D.localComponent v).IsIrreducible) (hP : (P.localComponent v).IsIrreducible) :
    Nonempty ((Langlands.twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
      (D.localComponent v).representation).Equiv (P.localComponent v).representation) := by
  let U := S.determinantTwist χ hT.1
  obtain ⟨e⟩ : Nonempty (U.Equivalence T) :=
    (S.determinantTwist_isFiniteOrderDeterminantTwist χ hT.1).target_equivalent hT
  let ψ := (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
  let V := (D.localComponent v).determinantTwist χ hT.1
  let Q' : CuspidalSpectralPresentation.{uF, uV} T := (D.determinantTwist χ hT.1).transport e
  have hclass : (Q'.localComponent v).isoClass = V.isoClass :=
    ((D.determinantTwist χ hT.1).transport_localComponent_isoClass e v).trans
      (D.determinantTwist_localComponent_isoClass χ hT.1 v)
  obtain ⟨eQ⟩ := (LocalRealization.isoClass_eq_iff (Q'.localComponent v) V).mp hclass
  let eTwist : (Langlands.twist ψ (D.localComponent v).representation).Equiv
      (Q'.localComponent v).representation :=
    ((D.localComponent v).determinantTwistRepresentationEquiv χ hT.1).trans eQ.symm
  have hQ' : (Q'.localComponent v).IsIrreducible :=
    (Langlands.isIrreducible_iff_of_equiv eTwist).mp
      ((isIrreducible_twist_iff ψ (D.localComponent v).representation).mpr hD)
  obtain ⟨eP⟩ := Q'.nonempty_localComponent_equiv P v hQ' hP
  exact ⟨eTwist.trans eP⟩

private theorem distribution_eq_of_equivalent_twist_on_support
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (μ : Measure G) [μ.IsHaarMeasure] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (hρ : IsAdmissible ρ) (hτ : IsAdmissible τ) {ψ : G →* ℂˣ}
    (hψ : IsOpen (ψ.ker : Set G)) (e : (Langlands.twist ψ ρ).Equiv τ)
    (f : SchwartzBruhat G) (h : ∀ g, f g ≠ 0 → ψ g = 1) :
    Character.distribution μ ρ hρ f = Character.distribution μ τ hτ f := by
  have hTwist := (isAdmissible_twist_iff ψ ρ hψ).mpr hρ
  have hweight : characterMultiplyTest ψ hψ f = f := by
    ext g
    rw [characterMultiplyTest_apply]
    by_cases hfg : f g = 0
    · simp [hfg]
    · simp [h g hfg]
  have he := Character.distribution_eq_of_equivariant μ _ hTwist _ hτ e.toLinearEquiv
    (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap)
  rw [← he, ← twistedDistribution_one μ _ hTwist,
    twistedDistribution_twist_eq_comp μ _ hρ 1 ψ hψ hTwist, LinearMap.comp_apply,
    hweight, twistedDistribution_one]

section LocalTrace

local instance normTwistValuativeRel (v : FinitePlace K) : ValuativeRel (v.adicCompletion K) :=
  (CompletionPadic.topologicalData v).valuativeRel
local instance normTwistLocalField (v : FinitePlace K) :
    IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
local instance normTwistT2 (r : ℕ) (v : FinitePlace K) : T2Space (FiniteLocalGL K r v) :=
  LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) r
local instance normTwistLocallyCompact (r : ℕ) (v : FinitePlace K) :
    LocallyCompactSpace (FiniteLocalGL K r v) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) r
local instance normTwistTotallyDisconnected (r : ℕ) (v : FinitePlace K) :
    TotallyDisconnectedSpace (FiniteLocalGL K r v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) r
local instance normTwistMeasurable (r : ℕ) (v : FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K r v) := borel _
local instance normTwistBorel (r : ℕ) (v : FinitePlace K) :
    BorelSpace (FiniteLocalGL K r v) := ⟨rfl⟩

/-- A norm-trivial determinant twist preserves the local trace on tests supported at
norm determinants. The two presentations can use different factor universes. -/
theorem distribution_eq_of_normTrivialDeterminantTwist
    {r : ℕ} {S T : CuspidalOperatorRealization K r}
    (D : CuspidalSpectralPresentation.{uF, uV} S) (P : CuspidalSpectralPresentation.{uF, uW} T)
    (χ : HeckeCharacter K) (hχ : χ.IsTrivialOnNorm L)
    (hT : S.IsFiniteOrderDeterminantTwist χ T) (v : FinitePlace K)
    (hD : (D.localComponent v).IsIrreducible) (hP : (P.localComponent v).IsIrreducible)
    (hπ : (D.localComponent v).IsAdmissible) (hτ : (P.localComponent v).IsAdmissible)
    (μ : Measure (FiniteLocalGL K (r + 1) v)) [μ.IsHaarMeasure]
    (f : SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (hf : ∀ g, f g ≠ 0 → GeneralLinear.determinant g ∈
      (Units.map (Algebra.norm (v.adicCompletion K) : (v.adicCompletion K ⊗[K] L) →* _)).range) :
    Character.distribution μ (D.localComponent v).representation hπ f =
      Character.distribution μ (P.localComponent v).representation hτ f := by
  obtain ⟨e⟩ := nonempty_localComponent_equiv_of_determinantTwist D P χ hT v hD hP
  refine distribution_eq_of_equivalent_twist_on_support μ hπ hτ
    (χ.finiteLocalDeterminant_isOpen_ker (r + 1) hT.1 v) e f fun g hfg => ?_
  obtain ⟨a, ha⟩ := hf g hfg
  change χ.finiteLocalDeterminant (r + 1) v g = 1
  rw [χ.finiteLocalDeterminant_eq_finiteComponent_det]
  exact ha ▸ Langlands.Global.HeckeCharacter.finiteComponent_tensorUnitNorm_eq_one χ hχ v a

end LocalTrace

end Langlands.Automorphic.Unramified
