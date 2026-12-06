import Langlands.Automorphic.Unramified.WeakInductionPairEulerValues
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement
import Langlands.BaseChange.PadicPairEulerFieldPullback
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement

/-! # Global cuspidal realization of a discrete-series κ-lift -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v uV uW

namespace Langlands.BaseChange

open Automorphic Automorphic.CuspidalOperatorRealization
open GeneralLinear Global Global.AdelicFunctoriality Global.CuspidalPairFunctionalEquation
open JacquetLanglands
open scoped NumberField FiniteExtension TensorProduct

local instance rationalAddCommGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance continuousAddCommGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance smoothAddCommGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance formsAddCommGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance localAddCommGroup {K : Type} [Field K] [NumberField K]
    {n : ℕ} {p : FinitePlace K} (A : LocalRealization K n p) :
    AddCommGroup A.Space := Submodule.addCommGroup _

/-- In the split-at-infinity globalization of a cyclic local extension, a
specified discrete-series source and its specified κ-lift are the local
components of a cuspidal source and a cuspidal weak induction of it. -/
def CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d r n : ℕ), IsCyclicAlgebra σ₀ d → ∀ (hn : (r + 1) * d = n + 1),
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
      [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
      (σK : L ≃ₐ[K] L), IsCyclicAlgebra σK d →
      (∀ w : InfinitePlace K, TraceFormula.IsCyclicShiftSplit K L w.Completion σK d) →
    ∀ (p : FinitePlace K) (φ : p.adicCompletion K ≃+* F)
      (ψ : p.adicCompletion K ⊗[K] L ≃+* E),
      Continuous φ → Continuous φ.symm →
      (∀ a : p.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
      (∀ y : p.adicCompletion K ⊗[K] L,
        ψ (Algebra.TensorProduct.congr
          (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] _) σK y) = σ₀ (ψ y)) →
      (letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
        moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
       Continuous ψ ∧ Continuous ψ.symm) →
      (∀ (S : Finset (FinitePlace K)) (N : ℕ),
        ∃ v : FinitePlace K, v ∉ S ∧ N ≤ Ideal.absNorm v.asIdeal ∧
          TraceFormula.IsCyclicShiftSplit K L (v.adicCompletion K) σK d) →
      (∀ (S : Finset (FinitePlace K)) (N : ℕ),
        ∃ v : FinitePlace K, v ∉ S ∧ N ≤ Ideal.absNorm v.asIdeal ∧
          (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal).IsPrime) →
    ∀ (q : FinitePlacesAbove L p) (hq : ∀ q' : FinitePlacesAbove L p, q' = q)
      (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W)
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear ((r + 1) * d) F) V)
      (hπ : IsAdmissible π) (A : Module.End ℂ V) (c : ℂ),
      τ.IsIrreducible → ∀ hτ : IsSquareIntegrable τ, π.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c →
      haveI : q.1.asIdeal.LiesOver p.asIdeal := q.2
      let θ := ψ.symm.trans (tensorUniqueCompletion p q hq).toRingEquiv
      ∃ (S : CuspidalOperatorRealization K n) (T : CuspidalOperatorRealization L r)
        (P : CuspidalSpectralPresentation.{0, 0} S) (Q : CuspidalSpectralPresentation.{0, 0} T),
        HasIrreducibleAdmissibleComponents P ∧ HasIrreducibleAdmissibleComponents Q ∧
        S.isoClass.IsWeakInductionOf.{0, 0, 0, 0} T.isoClass ∧
        Nonempty (Representation.Equiv
          ((P.localComponent p).representation.comp (rankFieldMap hn φ.symm)) π) ∧
        Nonempty (Representation.Equiv
          ((Q.localComponent q.1).representation.comp (rankFieldMap rfl θ)) τ)

end Langlands.BaseChange
