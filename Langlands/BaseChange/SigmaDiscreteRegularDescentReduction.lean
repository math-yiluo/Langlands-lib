import Langlands.BaseChange.SigmaDiscreteRegularDescentLocalModel
import Langlands.BaseChange.SigmaDiscreteRegularDescentRankZero
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.RegularSigmaLiftSquareIntegrableStatement
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.TraceFormula.CyclicFieldGlobalizationProof
import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationStatement

/-! # Reduction of the regular σ-descent to two global statements and a local criterion

The descent of a σ-discrete series on regular test functions follows from two global
statements, the twisted globalization of a σ-discrete series and the descent with a trace
identity of a σ-stable cusp, and from a local criterion, the square-integrability of a generic
unitarizable regular σ-descent. The rank-zero case needs none of them.
-/

noncomputable section

set_option autoImplicit false

universe u v uV uW

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Automorphic
open scoped TensorProduct

local instance regularDescentRationalAddCommGroup {K : Type} [Field K] [NumberField K] {n : ℕ} :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance regularDescentContinuousAddCommGroup {K : Type} [Field K] [NumberField K] {n : ℕ} :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance regularDescentSmoothAddCommGroup {K : Type} [Field K] [NumberField K] {n : ℕ} :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance regularDescentFormAddCommGroup {K : Type} [Field K] [NumberField K] {n : ℕ} :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance regularDescentLocalAddCommGroup {K : Type} [Field K] [NumberField K] {n : ℕ}
    {v : Langlands.Global.FinitePlace K} (A : LocalRealization K n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 4000000 in
/-- **Regular σ-descent in positive rank from the global statements.** -/
theorem exists_isRegularSigmaLift_succ_of_globalization
    (hD2 : TraceFormula.SigmaDiscreteTwistedGlobalizationStatement.{0, 0, uW, 0})
    (hD3 : TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement.{0, 0, 0, 0})
    (hSq : RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l) {r : ℕ}
    [T2Space (GeneralLinear (r + 1) F)] [LocallyCompactSpace (GeneralLinear (r + 1) F)]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) F)]
    [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear (r + 1) E) W} (hρ : IsAdmissible ρ)
    (hD : IsSigmaDiscreteSeries σ (r + 1) ρ) (A : SigmaIntertwiner σ (r + 1) ρ) :
    ∃ (V : Type uV) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (GeneralLinear (r + 1) F) V) (hπ : IsAdmissible π) (c : ℂ),
      π.IsIrreducible ∧ IsSquareIntegrable π ∧ IsRegularSigmaLift σ l π hπ ρ hρ A c := by
  classical
  obtain ⟨K, L, _, _, _, _, _, σK, hcyc, hinf, ⟨v₀, φ, ψ, hφ, hφ', hψa, hψσ, hψ, hψ'⟩,
    hsplit, -⟩ := TraceFormula.cyclicFieldGlobalization F E σ l hσ (Field.toIsField E)
  let Kv := v₀.adicCompletion K
  let D := Kv ⊗[K] L
  let : ValuativeRel Kv := (CompletionPadic.topologicalData v₀).valuativeRel
  have : IsNonarchimedeanLocalField Kv := (CompletionPadic.topologicalData v₀).localField
  let : TopologicalSpace D := moduleTopology Kv D
  have : IsModuleTopology Kv D := ⟨rfl⟩
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing Kv D
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : CompactSpace (AdeleQuotient L) := compactSpace_adeleQuotient L
  have : Module.Finite K L := hcyc.1
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have : Subsingleton (FinitePlacesAbove L v₀) :=
    subsingleton_finitePlacesAbove_of_tensorField v₀ ψ
  let w : FinitePlacesAbove L v₀ := Classical.arbitrary _
  have hw : ∀ w' : FinitePlacesAbove L v₀, w' = w := fun w' => Subsingleton.elim _ _
  obtain ⟨v₁, hv₁, -, hs₁⟩ := hsplit {v₀} 0
  obtain ⟨v₂, hv₂, -, hs₂⟩ := hsplit {v₀, v₁} 0
  obtain ⟨v₃, hv₃, -, hs₃⟩ := hsplit {v₀, v₁, v₂} 0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁ hv₂ hv₃
  let σv : D ≃ₐ[Kv] D := Algebra.TensorProduct.congr AlgEquiv.refl σK
  let κψ := generalLinearRingEquiv (n := r + 1) ψ hψ hψ'
  let ρD := ρ.comp κψ.toMonoidHom
  have hρD : IsSigmaDiscreteSeries σv (r + 1) ρD :=
    hD.comp_generalLinearRingEquiv ψ hψ hψ' hψσ
  obtain ⟨T, P, hT, hgal, hsc₁, hsc₂, hPI, hPA, ⟨e⟩⟩ :=
    hD2 K L σK l hcyc hinf v₀ w hw v₁ v₂ v₃ (Ne.symm hv₂.2) (Ne.symm hv₃.2.1)
      (Ne.symm hv₃.2.2) hv₁ hv₂.1 hv₃.1 hs₁ hs₂ hs₃ r W ρD hρD
  obtain ⟨S, Q, hS, -, hQI, hQA, hπ, hP, A₀, c₀, hc₀, hid⟩ :=
    hD3 K L σK l hcyc hinf v₀ w hw v₁ v₂ (Ne.symm hv₂.2) hs₁ hs₂ r T P hT hgal hsc₁ hsc₂ hPI hPA
  have := LocalFieldTopology.generalLinear_t2Space Kv (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Kv (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Kv (r + 1)
  have : Module.Finite Kv D := (hcyc.scalarExtension Kv).1
  have := generalLinear_t2Space_of_finite Kv D (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite Kv D (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite Kv D (r + 1)
  have hlift := IsRegularSigmaLift.transport (l := l) (σ := σv) ⟨hc₀, hid⟩ hπ
    (Representation.Equiv.refl _) hρD.1 e
  have hF : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have hab (x : Kv) : ψ (algebraMap Kv D x) = algebraMap F E (φ x) := hψa x
  have hsq : IsSquareIntegrable (Q.localComponent v₀).representation := by
    let : Field D := (ψ.toMulEquiv.isField (Field.toIsField E)).toField
    have : CharZero Kv := charZero_of_injective_algebraMap (algebraMap K Kv).injective
    obtain ⟨ψa, hgen⟩ := Q.exists_generic_at_completion hS v₀ hQI hQA
    have huni := cuspidalUnitaryLocalUnitarity K r S hS Q v₀ hQI hQA
    exact hSq Kv D σv l r (hcyc.scalarExtension Kv) ρD hρD.1 hρD (A₀.transport e)
      (Q.localComponent v₀).representation hπ ψa hgen huni c₀ hlift
  obtain ⟨V, _, _, π, hπ', c, hI, hS', hc⟩ :=
    exists_isRegularSigmaLift_of_ringEquiv φ ψ hφ hφ' hψ hψ' hab hψσ hF hρ
      hD.2.1 A hQI hsq hlift
  exact ⟨V, _, _, π, hπ', c, hI, hS', hc⟩

/-- **Regular σ-descent from the global statements.** The twisted globalization of σ-discrete
series, the descent with a trace identity of σ-stable cusps and the square-integrability of a
generic unitarizable regular σ-descent, at the indicated universes, imply
`SigmaDiscreteRegularDescentStatement` at all universes. -/
theorem sigmaDiscreteRegularDescentStatement_of_globalization
    (hD2 : TraceFormula.SigmaDiscreteTwistedGlobalizationStatement.{0, 0, uW, 0})
    (hD3 : TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement.{0, 0, 0, 0})
    (hSq : RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW}) :
    SigmaDiscreteRegularDescentStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hσ
  have : Module.Finite F E := hσ.1
  intro W _ _ ρ hρ hD A
  cases n with
  | zero => exact exists_isRegularSigmaLift_zero σ l hρ hD.2.1 A
  | succ r =>
    have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    have := generalLinear_t2Space_of_finite F E (r + 1)
    have := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
    have := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
    exact exists_isRegularSigmaLift_succ_of_globalization hD2 hD3 hSq hσ hρ hD A

end Langlands.BaseChange
