import Langlands.BaseChange.EllipticNormCriterion
import Langlands.BaseChange.EllipticTraceIdentityTransport
import Langlands.BaseChange.EllipticTraceRigidity
import Langlands.BaseChange.EllipticTransfer
import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.SigmaStableSupercuspidalDescentReduction
import Langlands.Representation.Classification.SupercuspidalTwist

/-! # Supercuspidal descent from an elliptic twisted trace identity -/

noncomputable section

set_option autoImplicit false

universe u v uV uV₀ uW

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory
open Langlands.QuotientIntegration TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {E : Type v} [Field E] [Algebra K E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology K E]

/-- Over a cyclic extension of nonarchimedean local fields, an elliptic twisted trace identity
with an irreducible supercuspidal representation upstairs makes the irreducible admissible
representation downstairs supercuspidal, given `CuspidalSigmaLiftExistenceStatement`. -/
theorem isSupercuspidal_of_ellipticTwistedTraceIdentity
    (hExist : CuspidalSigmaLiftExistenceStatement.{u, v, uV₀, uW})
    (σ : E ≃ₐ[K] E) (l : ℕ) (hcyc : IsCyclicAlgebra σ l) {n : ℕ} (hn : 0 < n)
    [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
    [TotallyDisconnectedSpace (GeneralLinear n K)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n K) V) (hπ : IsAdmissible π) (hπI : π.IsIrreducible)
    (τ : Representation ℂ (GeneralLinear n E) W) (hτ : GeneralLinear.IsSupercuspidal τ)
    (hτI : τ.IsIrreducible) (hid : HasEllipticTraceIdentity σ l π hπ τ) :
    GeneralLinear.IsSupercuspidal π := by
  obtain ⟨hτAdm, A, c, hc, htrace⟩ := hid
  have hDescent : SigmaStableSupercuspidalDescentStatement.{u, v, uV₀, uW} :=
    sigmaStableSupercuspidalDescentReduction hExist
  obtain ⟨V₀, addV₀, modV₀, π₀, hπ₀, c₀, hπ₀I, hlift⟩ :=
    hDescent K E σ l n hcyc hn τ hτ hτI A
  let := addV₀
  let := modV₀
  let _ : MeasurableSpace (GeneralLinear n K) := borel _
  have _ : BorelSpace (GeneralLinear n K) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  let μK : Measure (GeneralLinear n K) := Measure.haar
  let μE : Measure (GeneralLinear n E) := Measure.haar
  have : μK.IsHaarMeasure := by dsimp [μK]; infer_instance
  have : μE.IsHaarMeasure := by dsimp [μE]; infer_instance
  let N : Subgroup Kˣ := (Units.map (Algebra.norm K : E →* K)).range
  obtain ⟨hNopen, hNfin⟩ := hcyc.normRange_isOpen_finiteIndex
  have hcomparison (f : SchwartzBruhat (GeneralLinear n K))
      (hf : IsEllipticSupported (f : GeneralLinear n K → ℂ))
      (hdet : ∀ g : GeneralLinear n K, f g ≠ 0 → determinant g ∈ N) :
      Character.distribution μK π hπ f = (c₀ / c) * Character.distribution μK π₀ hπ₀.1 f := by
    have hvan : VanishesOffNorms σ l μK (f : GeneralLinear n K → ℂ) :=
      vanishesOffNorms_of_isNorm_support hcyc μK (fun g hg =>
        (ellipticNormCriterion K E σ l n hcyc g (hf g hg)).mpr (hdet g hg))
    obtain ⟨φ, hφ, hconc⟩ := (ellipticTransfer K E σ l n hcyc μK μE
      inferInstance inferInstance).2 f hf hvan
    have htraceEq := (htrace μK μE φ f hφ hf hdet hconc).symm.trans (hlift.2 μK μE φ f hconc)
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm _ c]
    exact htraceEq
  obtain ⟨χ, hχ, ⟨e⟩⟩ := ellipticTraceRigidity.{u, uV, uV₀} K n N hNopen hNfin
    π hπ π₀ hπ₀ hπI hπ₀I (c₀ / c) (div_ne_zero hlift.1 hc) μK hcomparison
  have hχopen : IsOpen (((χ.comp determinant).ker : Subgroup (GeneralLinear n K)) :
      Set (GeneralLinear n K)) := by
    have hker : IsOpen (χ.ker : Set Kˣ) := Subgroup.isOpen_mono (fun x hx => hχ x hx) hNopen
    exact hker.preimage Matrix.GeneralLinearGroup.continuous_det
  have hdet : (determinant : GeneralLinear n K →* Kˣ).ker ≤ (χ.comp determinant).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  exact (isSupercuspidal_iff_of_equiv e).mpr ((isSupercuspidal_twist_iff _ hχopen hdet π₀).mpr hπ₀)

end Langlands.BaseChange
