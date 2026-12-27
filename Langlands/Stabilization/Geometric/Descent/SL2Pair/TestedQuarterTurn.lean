import Langlands.Stabilization.Geometric.Descent.SL2Pair.RawQuarterTurn
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelSum
import Langlands.Stabilization.Geometric.Descent.NeutralGermLabels
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Stabilizers

/-! # Distributional descent at the quarter turn before normalization of the basis -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

attribute [local instance] GeometricTests.partTopology

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "q₀" => modelOrbit hc h hr S hj hS
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (p₀))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "J₀" => modelSlice hc h hr S hj
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "i₀" => quarterTurnLabel hc h hr S hj hS D
local notation "I₀" => RationalFibre (TrivialQuotient.globalExtension (G₀)) (D.semisimple (γ₀))

/-- The invariant rational sum with inner terms that are linear forms on
ambient tests. Linearity follows from the support calculation for this fibre. -/
def quarterTurnSumForm (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (g : RationalFibre (TrivialQuotient.globalExtension (globalGroup ℚ h hr))
      (D.semisimple (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass)) →
        T.space →ₗ[ℂ] ℂ) : T.space →ₗ[ℂ] ℂ where
  toFun φ := quarterTurnSum h hr S hj hS D (fun i => g i φ)
  map_add' φ ψ := by simp only [quarterTurnSum_eq hc, map_add]
  map_smul' z φ := by simp only [quarterTurnSum_eq hc, map_smul, RingHom.id_apply]

namespace RawQuarterTurn

private theorem rescale {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B D : V} {b z : ℂˣ} (h : (b : ℂ) • B = (z : ℂ) • D) :
    B = ((b⁻¹ * z : ℂˣ) : ℂ) • D := by
  rw [Units.val_mul, mul_smul, ← h, ← mul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    (ho : RawQuarterTurn hS R f a)
    (hp : f.Projection (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a)

include ho hp hu in
/-- One scalar controls both changes of normalization, even at zero coefficients. -/
theorem scale : ∃ u : ℂˣ, D.invariant (γ₀) = (u : ℂ) • R.ordinary (l₀) ∧
    C.aEll (γ₀) * (u : ℂ) = A.aEll (α₀) ∧
    ∀ hB : R.BasisOn ((J₀).ordinaryFamily D (γ₀).1),
      R.neutralLabels (model_subsingleton_components hc h hr S) hB (l₀) = (i₀) ∧ u = 1 := by
  obtain ⟨y, m, n, b, d, z, hy, hclass, hmeet, hm, hn, hz, he⟩ := ho
  have hα := modelIndex_mem_ΓellUnip hc h hr S hj hS E
  have heq : E.orbital y.orbitalClass = (α₀) :=
    ((unipotentClass E (fun _ => modelLevels) hu.good y (y.mem_Γunip_of_one E hy)).2.2.2.2.2.2.1
      (q₀) hα.2).mpr hclass
  have hl : E.orbital y.orbitalClass = (l₀).val := heq
  refine ⟨b⁻¹ * (z * d), ?_, ?_, fun hB => ?_⟩
  · exact rescale ((R.matchesMeasure_iff_smul hm hn hl z).mp hz)
  · have hyproj : a.Projection (q := TrivialQuotient.globalExtension (H₀)) A
        (E.orbital y.orbitalClass) (fun _ => modelLevels) := by
      rw [heq]
      exact hu.projection_of_unipotent hα.1 hα.2 (modelIndex_admissible hc h hr S hj hS E)
    have hyiso : TrivialQuotient.Isolated (fun _ => modelLevels) y :=
      .of_one ⟨_, hS (infinite_mem_essentialPlaces ℚ Rat.infinitePlace)⟩ hy hmeet
    refine (congrArg (fun v => v * ((b⁻¹ * (z * d) : ℂˣ) : ℂ))
      ((quarterTurn_isolated hc h hr S hj hS).coefficient hp hm)).trans
      (Eq.trans ?_ ((hyiso.coefficient hyproj hn).symm.trans (congrArg A.aEll heq)))
    rw [he, invariantWeight_c (component ℚ).reductive S hc, quarterTurn_stabilizer_card hc h hr S hj hS,
      Nat.cast_one, inv_one, one_mul, one_mul, Units.val_mul, Units.val_mul]
    rw [mul_assoc (a y n / (z : ℂ)) (b : ℂ), ← mul_assoc (b : ℂ) (↑b⁻¹ : ℂ),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← mul_assoc,
      div_mul_cancel₀ _ z.ne_zero]
  · obtain ⟨hi, hb⟩ := (R.matchesMeasure_neutral_iff (model_subsingleton_components hc h hr S)
      hB hm hn hl (i₀).property z).mp hz
    exact ⟨hi, by rw [hb, inv_mul_cancel]⟩

include ho hp hu in
/-- Equality of distributions with arbitrary inner forms on the other
rational classes. -/
theorem distribution (g : (I₀) → T.space →ₗ[ℂ] ℂ) :
    C.aEll (γ₀) • D.invariant (γ₀) = quarterTurnSumForm hc h hr S hj hS D
      (Function.update g (d₀) (A.aEll (α₀) • R.ordinary (l₀))) := by
  obtain ⟨u, hform, hcoeff, _⟩ := ho.scale hp hu
  rw [hform, ← mul_smul, hcoeff]
  ext φ
  simp [quarterTurnSumForm, quarterTurnSum_eq hc]

include ho hp hu in
/-- Compare the actual summands on matched tests before requiring that the
ambient basis have Jordan normalization. -/
theorem tested (φ : T.space) (ψ : U.space) (ht : (J₀).Matches D E .ordinary φ ψ)
    (g : (I₀) → ℂ) :
    C.aEll (γ₀) * D.invariant (γ₀) φ = quarterTurnSum h hr S hj hS D
      (Function.update g (d₀) (A.aEll (α₀) * E.invariant (α₀) ψ)) := by
  obtain ⟨u, hform, hcoeff, _⟩ := ho.scale hp hu
  have he : R.ordinary (l₀) φ = E.invariant (α₀) ψ :=
    R.agrees_of_subsingleton (model_subsingleton_components hc h hr S) (l₀) φ ψ ht
  rw [quarterTurnSum_eq hc, Function.update_self, hform, LinearMap.smul_apply, smul_eq_mul,
    ← mul_assoc, hcoeff]
  exact congrArg (fun z => A.aEll (α₀) * z) he

include ho hp hu in
theorem normalized (hB : R.BasisOn ((J₀).ordinaryFamily D (γ₀).1)) :
    (R.neutralLabels (model_subsingleton_components hc h hr S) hB).symm (i₀) = (l₀) ∧
    D.invariant (γ₀) = R.ordinary (l₀) ∧ C.aEll (γ₀) = A.aEll (α₀) := by
  obtain ⟨u, hform, hcoeff, hb⟩ := ho.scale hp hu
  obtain ⟨hi, rfl⟩ := hb hB
  exact ⟨by rw [← hi, Equiv.symm_apply_apply], by simpa using hform, by simpa using hcoeff⟩

end RawQuarterTurn
end Langlands.Stabilization.Geometric.Descent.SL2Pair
