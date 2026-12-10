import Langlands.BaseChange.CompactSlopeConstantTerm
import Langlands.BaseChange.KappaVanDijk
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Unramified twists of induced determinant-twisted traces on a slope -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] {n : ℕ}

private theorem kappaIntertwiner_twist
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GeneralLinear n F) V} {κ : Fˣ →* Circle}
    {A : Module.End ℂ V} (hA : IsKappaIntertwiner κ ρ A)
    (χ : GeneralLinear n F →* ℂˣ) : IsKappaIntertwiner κ (twist χ ρ) A := by
  refine ⟨hA.1, fun g => ?_⟩
  change ((χ g : ℂ) • ρ g) ∘ₗ A =
    (κ (determinant g) : ℂ) • (A ∘ₗ ((χ g : ℂ) • ρ g))
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hA.2 g, smul_comm]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))

/-- On the slope `a / b` cutoff, twisting the inducing factors by independent determinant
characters with parameters `z i` multiplies the induced twisted trace by the monomial
with block exponents `d i`, where `b * d i = a * B.size i`. -/
def KappaCompactInducedUnramifiedTraceStatement : Prop :=
  ∀ (a : ℤ) (b : ℕ) (c : Fˣ), 0 < b → (LocalFieldData.ofInstances F).ord (c : F) = -a →
    ∀ (z : Fin B.length → ℂˣ) (d : Fin B.length → ℤ),
      (∀ i, (b : ℤ) * d i = a * (B.size i : ℤ)) →
      let πz := fun i => twist (determinantUnramified F (B.size i) (z i)) (π i)
      let hπz : ∀ i, IsAdmissible (πz i) := fun i =>
        (isAdmissible_twist_iff _ _ (isOpen_ker_determinantUnramified F _ _)).mpr (hπ i)
      let hAz : ∀ i, IsKappaIntertwiner κ (πz i) (A i) := fun i =>
        kappaIntertwiner_twist (hA i) _
      letI : MeasurableSpace (GeneralLinear n F) := borel _
      haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure], μ (standardMaximalCompact F n) = 1 →
        ∀ f : SchwartzBruhat (GeneralLinear n F),
          twistedDistribution μ ((LocalFieldData.ofInstances F).normalizedProductInduced B πz)
              (isAdmissible_normalizedProductInduced B πz hπz)
              (inducedKappaIntertwiner B κ hκ πz A hAz) (compactSlopeCutoff n c b f) =
            (∏ i, (↑(z i ^ d i) : ℂ)) *
              twistedDistribution μ ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
                (isAdmissible_normalizedProductInduced B π hπ)
                (inducedKappaIntertwiner B κ hκ π A hA) (compactSlopeCutoff n c b f)

set_option maxHeartbeats 600000 in
theorem kappaCompactInducedUnramifiedTrace :
    KappaCompactInducedUnramifiedTraceStatement B π hπ κ hκ A hA := by
  classical
  intro a b c hb hc z d hd πz hπz hAz
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace (B.Levi F) := borel _
  let _ : BorelSpace (B.Levi F) := ⟨rfl⟩
  intro μG _ hμG f
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F n
  let φ := compactSlopeCutoff n c b f
  let ψ := kappaParabolicConstantTerm F B κ hκ φ
  have hψ (x : B.Levi F) :=
    kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ μU
      (orbitalDescentRadicalHaar_integral B) μK φ x
  rw [kappaVanDijk F n B V πz hπz κ hκ A hAz μG μM μU μK hμG
      (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) φ ψ hψ,
    kappaVanDijk F n B V π hπ κ hκ A hA μG μM μU μK hμG
      (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) φ ψ hψ]
  let ρ := FiniteTensor.external π
  let ξ := leviUnramified F B id z
  have hρ := FiniteTensor.isAdmissible_external π hπ
  have hξ := isOpen_ker_leviUnramified F B id z
  have htwist := (isAdmissible_twist_iff ξ ρ hξ).mpr hρ
  have hext : FiniteTensor.external πz = twist ξ ρ :=
    (twist_external_piProductCharacter (fun i => determinantUnramified F (B.size i) (z i)) π).symm
  have htrace {η : Representation ℂ (B.Levi F) (PiTensorProduct ℂ V)}
      (hη : IsAdmissible η) (h : η = twist ξ ρ) :
      twistedDistribution μM η hη (PiTensorProduct.map A) =
        twistedDistribution μM (twist ξ ρ) htwist (PiTensorProduct.map A) := by
    subst η
    rfl
  change twistedDistribution μM (FiniteTensor.external πz)
      (FiniteTensor.isAdmissible_external πz hπz) (PiTensorProduct.map A) ψ =
    (∏ i, (↑(z i ^ d i) : ℂ)) * twistedDistribution μM ρ hρ (PiTensorProduct.map A) ψ
  rw [htrace _ hext, twistedDistribution_twist_eq_comp μM ρ hρ (PiTensorProduct.map A) ξ hξ htwist,
    LinearMap.comp_apply]
  have htest : characterMultiplyTest ξ hξ ψ = (∏ i, (↑(z i ^ d i) : ℂ)) • ψ := by
    ext x
    rw [characterMultiplyTest_apply]
    change (ξ x : ℂ) * ψ x = (∏ i, (↑(z i ^ d i) : ℂ)) * ψ x
    by_cases hx : x ∈ compactSlopeLeviSet B c b
    · have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
      have horder (i : Fin B.length) :
          (determinantOrderHom F (B.size i) (x i)).toAdd = d i :=
        mul_left_cancel₀ hb' ((determinantOrder_of_mem_compactSlopeSet hc (hx i)).trans (hd i).symm)
      change (leviUnramified F B id z x : ℂ) * ψ x = _
      rw [leviUnramified_apply, Units.coe_prod]
      simp only [id_eq, horder]
    · have hzero : ψ x = 0 := by
        change kappaParabolicConstantTerm F B κ hκ (compactSlopeCutoff n c b f) x = 0
        rw [kappaParabolicConstantTerm_compactSlopeCutoff, SchwartzBruhat.cutoff_apply,
          Set.indicator_of_notMem hx]
      simp only [hzero, mul_zero]
  rw [htest, map_smul, smul_eq_mul]

end Langlands.BaseChange
