import Langlands.Automorphic.LocalDeterminantTwist
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Representation.Character.SeparationProof

/-! # Local character distributions in the coordinates of the cyclic induction fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Global Langlands.JacquetLanglands
open Langlands.Global.AdelicFunctoriality
open MeasureTheory HarmonicAnalysis
open scoped NumberField FiniteExtension TensorProduct

universe u v

local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

private local instance {K : Type} [Field K] [NumberField K] (p : FinitePlace K) :
    ValuativeRel (p.adicCompletion K) :=
  FiniteCompletion.valuativeRel p

private local instance {K : Type} [Field K] [NumberField K] (p : FinitePlace K) :
    IsNonarchimedeanLocalField (p.adicCompletion K) :=
  FiniteCompletion.isNonarchimedeanLocalField p

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : T2Space (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_t2Space R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : LocallyCompactSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace R n

private local instance {R : Type*} [Field R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) :=
  borel _

private local instance {R : Type*} [Field R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) :=
  ⟨rfl⟩

/-- In the unique-place case the prescribed upper field and the actual upper completion
are bicontinuously isomorphic in the coordinates of the fibre statement. -/
theorem fibreUpperCompletion_bicontinuous
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (p : FinitePlace K) (w : AdelicFunctoriality.FinitePlacesAbove L p)
    (hw : ∀ q : AdelicFunctoriality.FinitePlacesAbove L p, q = w)
    {E : Type v} [Field E] [TopologicalSpace E]
    (ψ : p.adicCompletion K ⊗[K] L ≃+* E)
    (hψ : letI := moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
          Continuous ψ ∧ Continuous ψ.symm) :
    let θ := ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv
    Continuous θ ∧ Continuous θ.symm := by
  let := moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  obtain ⟨h, h'⟩ := tensorUniqueCompletion_bicontinuous p w hw
  exact ⟨h.comp hψ.2, hψ.1.comp h'⟩

/-- It suffices to transport coefficients entrywise and relabel rows and columns
to read the lower component at the rank of the restriction group. -/
def fibreReindexedGroupEquiv {K : Type} [Field K] [NumberField K] (p : FinitePlace K)
    {F : Type u} [Field F] [TopologicalSpace F]
    (φ : p.adicCompletion K ≃+* F) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    {n N : ℕ} (hn : n + 1 = N) :
    GeneralLinear N F ≃ₜ* GeneralLinear (n + 1) (p.adicCompletion K) :=
  (GeneralLinear.reindexContinuous (R := F) (finCongr hn)).symm.trans
    (generalLinearRingEquiv φ.symm hφ' hφ)

/-- The upper character distribution is unchanged when both the test function and
Haar measure are transported from the prescribed field to the actual completion. -/
def FibreOrdinaryDistributionTransportStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)]
    (r : ℕ) (T : CuspidalOperatorRealization L r)
    (P : CuspidalSpectralPresentation.{0, 0} T) (w : FinitePlace L)
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (θ : E ≃+* w.adicCompletion L) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
    (hP : IsAdmissible (P.localComponent w).representation),
    let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
    ∃ h : IsAdmissible (presentationComponentVia P w θ),
      ∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
        (f : SchwartzBruhat (GeneralLinear (r + 1) E)),
        letI := e.isHaarMeasure_map μ
        Character.distribution μ (presentationComponentVia P w θ) h f =
          Character.distribution (μ.map e) (P.localComponent w).representation hP
            (Hecke.TestFunction.pullback e.symm.toHomeomorph f)

theorem fibreOrdinaryDistributionTransport : FibreOrdinaryDistributionTransportStatement.{v} := by
  intro L _ _ _ r T P w E _ _ _ _ θ hθ hθ' hP e
  have h : IsAdmissible (presentationComponentVia P w θ) :=
    isAdmissible_comp_continuousMulEquiv _ e hP
  exact ⟨h, fun μ _ f => distribution_comp_equiv e μ _ hP h f⟩

/-- The lower twisted character distribution transports with the same linear endomorphism
on the local carrier, including when the rank is relabelled. -/
def FibreTwistedDistributionTransportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) (S : CuspidalOperatorRealization K n)
    (D : CuspidalSpectralPresentation.{0, 0} S) (p : FinitePlace K)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (φ : p.adicCompletion K ≃+* F) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    (N : ℕ) (hn : n + 1 = N) (hD : IsAdmissible (D.localComponent p).representation),
    let e := fibreReindexedGroupEquiv p φ hφ hφ' hn
    ∃ h : IsAdmissible (presentationComponentReindexed D p φ hn),
      ∀ (μ : Measure (GeneralLinear N F)) [μ.IsHaarMeasure]
        (A : Module.End ℂ (D.localComponent p).Space) (f : SchwartzBruhat (GeneralLinear N F)),
        letI := e.isHaarMeasure_map μ
        twistedDistribution μ (presentationComponentReindexed D p φ hn) h A f =
          twistedDistribution (μ.map e) (D.localComponent p).representation hD A
            (Hecke.TestFunction.pullback e.symm.toHomeomorph f)

theorem fibreTwistedDistributionTransport : FibreTwistedDistributionTransportStatement.{u} := by
  intro K _ _ _ n S D p F _ _ _ _ φ hφ hφ' N hn hD e
  have h : IsAdmissible (presentationComponentReindexed D p φ hn) :=
    isAdmissible_comp_continuousMulEquiv _ e hD
  exact ⟨h, fun μ _ A f => twistedDistribution_comp_equiv e μ _ hD h A f⟩

/-- A global determinant self-twist with the prescribed finite component supplies
a `κ`-intertwiner in the lower coordinates of the fibre identity. -/
def FibreKappaIntertwinerTransportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) (S : CuspidalOperatorRealization K n)
    (D : CuspidalSpectralPresentation.{0, 0} S) (p : FinitePlace K)
    (F : Type u) [Field F] (φ : p.adicCompletion K ≃+* F) (N : ℕ) (hn : n + 1 = N)
    (η : HeckeCharacter K) (κ : Fˣ →* Circle),
    (∀ a : (p.adicCompletion K)ˣ, η.finiteComponent p a = Circle.toUnits (κ (Units.map φ a))) →
    S.isoClass.IsFiniteOrderDeterminantTwist η S.isoClass →
    (D.localComponent p).IsIrreducible →
    ∃ A : Module.End ℂ (D.localComponent p).Space,
      IsKappaIntertwiner κ (presentationComponentReindexed D p φ hn) A

theorem fibreKappaIntertwinerTransport : FibreKappaIntertwinerTransportStatement.{u} := by
  intro K _ _ _ n S D p F _ φ N hn η κ hη hSelf hD
  let π := (D.localComponent p).representation
  let χ := (η.finiteComponent p).toMonoidHom.comp (GeneralLinear.determinant (n := n + 1))
  obtain ⟨B⟩ : Nonempty ((twist χ π).Equiv π) :=
    D.nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist D p η hSelf hD hD
  let A : Module.End ℂ (D.localComponent p).Space := B.toLinearEquiv.toLinearMap
  have hA : Function.Injective A := B.toLinearEquiv.injective
  have : Nontrivial (D.localComponent p).Space := CharacterSeparation.nontrivial_of_isIrreducible hD
  refine ⟨A, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : (D.localComponent p).Space)
    apply hx (hA ?_)
    simp [h]
  · intro g
    let x := (GeneralLinear.reindex (R := F) (finCongr hn)).symm g
    let k := Matrix.GeneralLinearGroup.map φ.symm.toRingHom x
    have hdet : Units.map φ (GeneralLinear.determinant k) = GeneralLinear.determinant g := by
      change Units.map φ (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.map φ.symm.toRingHom x)) = Matrix.GeneralLinearGroup.det g
      rw [Matrix.GeneralLinearGroup.map_det]
      have hmap : Units.map φ (Units.map φ.symm.toMonoidHom x.det) = x.det :=
        (Units.mapEquiv φ.toMulEquiv).apply_symm_apply x.det
      change Units.map φ (Units.map φ.symm.toMonoidHom x.det) = g.det
      rw [hmap]
      apply Units.ext
      exact Matrix.det_submatrix_equiv_self (finCongr hn) g.val
    have hκ : (η.finiteComponent p (GeneralLinear.determinant k) : ℂ) =
        (κ (GeneralLinear.determinant g) : ℂ) := by
      rw [hη, hdet]
      rfl
    apply LinearMap.ext
    intro z
    have hB := Representation.IntertwiningMap.isIntertwining (twist χ π) π B.toIntertwiningMap k z
    change A ((η.finiteComponent p (GeneralLinear.determinant k) : ℂ) •
      π k z) = π k (A z) at hB
    change π k (A z) = (κ (GeneralLinear.determinant g) : ℂ) • A (π k z)
    calc
      π k (A z) = A ((η.finiteComponent p (GeneralLinear.determinant k) : ℂ) • π k z) :=
        hB.symm
      _ = (η.finiteComponent p (GeneralLinear.determinant k) : ℂ) • A (π k z) :=
        A.map_smul _ _
      _ = (κ (GeneralLinear.determinant g) : ℂ) • A (π k z) :=
        congrArg (fun c : ℂ => c • A (π k z)) hκ

/-- The local changes of variables and the determinant self-twist used in the fibre comparison. -/
def CyclicInductionFibreLocalTransportStatement : Prop :=
  FibreOrdinaryDistributionTransportStatement.{v} ∧
    FibreTwistedDistributionTransportStatement.{u} ∧ FibreKappaIntertwinerTransportStatement.{u}

theorem cyclicInductionFibreLocalTransport : CyclicInductionFibreLocalTransportStatement.{u, v} :=
  ⟨fibreOrdinaryDistributionTransport, fibreTwistedDistributionTransport,
    fibreKappaIntertwinerTransport⟩

end Langlands.BaseChange
