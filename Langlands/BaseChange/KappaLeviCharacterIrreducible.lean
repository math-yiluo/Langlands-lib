import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof
import Langlands.BaseChange.ExternalTensorCharacterFunction
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.ExternalSubquotient
import Langlands.Representation.Tensor.ProductFiltration

/-! # Determinant-twisted character densities of irreducible Levi representations -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV

/-- A nonzero determinant-covariant endomorphism of an irreducible admissible
Levi representation is, in external tensor coordinates, a scalar times the tensor
of nonzero determinant-covariant factor endomorphisms. -/
def KappaLeviIntertwinerTensorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ (B : BlockShape n) (κ : Fˣ →* Circle)
      {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (B.Levi F) V), IsAdmissible ρ → ρ.IsIrreducible →
      ∀ A : Module.End ℂ V, A ≠ 0 →
      (∀ m : B.Levi F, ρ m ∘ₗ A = (leviKappaCharacter κ B m : ℂ) • (A ∘ₗ ρ m)) →
      ∃ (σ : ∀ i, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size i) F)),
        (∀ i, (σ i).IsIrreducible) ∧ (∀ i, (σ i).IsAdmissible) ∧
        ∃ (e : ρ.Equiv (FiniteTensor.external fun i => (σ i).representation))
          (T : ∀ i, Module.End ℂ (σ i)) (a : ℂ),
          (∀ i, IsKappaIntertwiner κ (σ i).representation (T i)) ∧
            e.toLinearEquiv.conj A = a • PiTensorProduct.map T

set_option maxHeartbeats 1400000 in
theorem kappaLeviIntertwinerTensor : KappaLeviIntertwinerTensorStatement.{u,uV} := by
  intro F _ _ _ _ _ n hn B κ V _ _ ρ hρ hIrrρ A hA₀ hA
  have hFac := CuspidalSupport.padicLeviAdmissibleFactorization.{u, uV}
    (CharZeroLocalField.residueChar F) (CharZeroLocalField.padicField F)
    (CharZeroLocalField.topologicalData F) n hn B
  obtain ⟨σ, hIrrσ, hAdmσ, ⟨e⟩⟩ :
      ∃ σ : ∀ i, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size i) F),
        (∀ i, (σ i).IsIrreducible) ∧ (∀ i, (σ i).IsAdmissible) ∧
          Nonempty (ρ.Equiv (B.blockTensor fun i => (σ i).representation)) :=
    hFac (show SmoothRep.{0, u, uV} ℂ (B.Levi F) from SmoothRep.of ρ hρ.1) hIrrρ hρ
  let π (i : Fin B.length) := (σ i).representation
  let ξ := FiniteTensor.external π
  let χ : B.Levi F →* ℂˣ := Circle.toUnits.comp (leviKappaCharacter κ B)
  let χᵢ (i : Fin B.length) : GeneralLinear (B.size i) F →* ℂˣ :=
    Circle.toUnits.comp (κ.comp determinant)
  have hχ : χ = piProductCharacter χᵢ := by
    ext m : 1
    rw [piProductCharacter_apply]
    change (Circle.toUnits.comp κ) (determinant (B.leviEmbedding F m)) =
      ∏ i, (Circle.toUnits.comp κ) (determinant (m i))
    rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
  let S : (twist χ ρ).IntertwiningMap ρ :=
    { toLinearMap := A
      isIntertwining' := fun m => by
        ext v
        change A ((χ m : ℂ) • ρ m v) = ρ m (A v)
        rw [map_smul]
        exact (LinearMap.congr_fun (hA m) v).symm }
  have hS : S ≠ 0 := fun h =>
    hA₀ (congrArg (fun f : (twist χ ρ).IntertwiningMap ρ => f.toLinearMap) h)
  let : ρ.IsIrreducible := hIrrρ
  let : (twist χ ρ).IsIrreducible := (isIrreducible_twist_iff χ ρ).mpr hIrrρ
  let eS := S.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero S).resolve_right hS)
  let e' : ρ.Equiv ξ := e
  let eξ : (twist χ ξ).Equiv ξ := ((twistEquiv χ e').symm.trans eS).trans e'
  have hTwist : twist χ ξ = FiniteTensor.external (fun i => twist (χᵢ i) (π i)) :=
    hχ ▸ twist_external_piProductCharacter χᵢ π
  let R : (FiniteTensor.external (fun i => twist (χᵢ i) (π i))).Equiv ξ :=
    (equivOfRepresentationEq hTwist.symm).trans eξ
  have hFactors (i : Fin B.length) : Nonempty ((twist (χᵢ i) (π i)).Equiv (π i)) :=
    CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
      ((isIrreducible_twist_iff (χᵢ i) (π i)).mpr (hIrrσ i)) (hIrrσ i)
      (FiniteTensor.isSubquotient_factor_of_external _ π hIrrσ
        (WeylBranchPieces.IsSubquotient.of_equiv R) i)
  let T (i : Fin B.length) := Classical.choice (hFactors i)
  let Tξ : (twist χ ξ).Equiv ξ :=
    (equivOfRepresentationEq hTwist).trans (FiniteTensorFiltration.externalCongr T)
  have hMap : Tξ.toLinearMap = PiTensorProduct.map (fun i => (T i).toLinearMap) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change PiTensorProduct.congr (fun i => (T i).toLinearEquiv) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.map (fun i => (T i).toLinearMap) (PiTensorProduct.tprod ℂ v)
    rw [PiTensorProduct.congr_tprod, PiTensorProduct.map_tprod]
    rfl
  let hAdmξ := FiniteTensor.isAdmissible_external π hAdmσ
  have hIrrξ := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e').mp hIrrρ
  obtain ⟨a, ha, _⟩ := admissibleSchur_scalarEndomorphism ξ hAdmξ hIrrξ
    (Tξ.symm.trans eξ).toIntertwiningMap
  have hConj : e'.toLinearEquiv.conj A =
      a • PiTensorProduct.map (fun i => (T i).toLinearMap) := by
    rw [← hMap]
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun L : ξ.IntertwiningMap ξ => L (Tξ v)) ha
    change eξ (Tξ.symm (Tξ v)) = a • Tξ v at hv
    rw [Tξ.symm_apply_apply] at hv
    exact hv
  have hT (i : Fin B.length) : IsKappaIntertwiner κ (π i) (T i).toLinearMap := by
    refine ⟨?_, fun g => ?_⟩
    · obtain ⟨v, hv⟩ := CentralEigenspaceSplitting.exists_ne_zero_of_isIrreducible (hIrrσ i)
      intro hz
      apply hv
      apply (T i).injective
      exact (LinearMap.congr_fun hz v).trans (map_zero (T i)).symm
    · ext v
      have hv := LinearMap.congr_fun ((T i).toIntertwiningMap.isIntertwining' g) v
      change (T i) ((χᵢ i g : ℂ) • π i g v) = π i g (T i v) at hv
      rw [map_smul] at hv
      exact hv.symm
  exact ⟨σ, hIrrσ, hAdmσ, e', (fun i => (T i).toLinearMap), a, hT, hConj⟩

/-- An irreducible admissible block Levi representation with a determinant-character-covariant
endomorphism has a twisted character density, locally constant at blockwise regular semisimple
elements. -/
def KappaLeviCharacterIrreducibleStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ (B : BlockShape n) (κ : Fˣ →* Circle),
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (B.Levi F) V) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ A : Module.End ℂ V, (∀ m : B.Levi F,
        ρ m ∘ₗ A = (leviKappaCharacter κ B m : ℂ) • (A ∘ₗ ρ m)) →
      ∃ Θ : B.Levi F → ℂ, IsTwistedCharacterFunction ρ hρ A Θ ∧
        ∀ m : B.Levi F, (∀ i, IsRegularSemisimple (m i)) → ∀ᶠ x in nhds m, Θ x = Θ m

theorem kappaLeviCharacterIrreducible : KappaLeviCharacterIrreducibleStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn B κ V _ _ ρ hρ hIrrρ A hA
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
  have : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  classical
  by_cases hA₀ : A = 0
  · subst A
    refine ⟨fun _ => 0, ?_, fun _ _ => Filter.Eventually.of_forall fun _ => rfl⟩
    let _ : MeasurableSpace (B.Levi F) := borel (B.Levi F)
    have _ : BorelSpace (B.Levi F) := ⟨rfl⟩
    intro μ _
    refine ⟨locallyIntegrable_zero, fun f => ?_⟩
    simpa using congrArg (fun D : Distribution (B.Levi F) => D f)
      (twistedDistribution_smul μ ρ hρ 0 1)
  obtain ⟨σ, hIrrσ, hAdmσ, e', T, a, hT, hConj⟩ :=
    kappaLeviIntertwinerTensor F n hn B κ ρ hρ hIrrρ A hA₀ hA
  let π (i : Fin B.length) := (σ i).representation
  let hAdmξ := FiniteTensor.isAdmissible_external π hAdmσ
  have hFactorDensity (i : Fin B.length) :
      ∃ Θ : GeneralLinear (B.size i) F → ℂ,
        IsTwistedCharacterFunction (π i) (hAdmσ i) (T i) Θ ∧
          ∀ g, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g :=
    kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage.{u, uV}
      determinantPreimageCharacterLocalIntegrability.{u, uV} F (B.size i) κ
      (π i) (hAdmσ i) (hIrrσ i) (T i) (hT i)
  choose Θ hΘ hLoc using hFactorDensity
  have hProduct := (isTwistedCharacterFunction_external π hAdmσ
    T Θ hΘ).smul a
  refine ⟨fun m => a * ∏ i, Θ i (m i), ?_, fun m hm => ?_⟩
  · let _ : MeasurableSpace (B.Levi F) := borel (B.Levi F)
    have _ : BorelSpace (B.Levi F) := ⟨rfl⟩
    intro μ _
    refine ⟨(hProduct μ).1, fun f => ?_⟩
    rw [← twistedDistribution_eq_of_equivalent μ hρ hAdmξ e' A, hConj]
    exact (hProduct μ).2 f
  · have hNear (i : Fin B.length) :
        ∀ᶠ x : B.Levi F in nhds m, Θ i (x i) = Θ i (m i) :=
      (continuous_apply i).continuousAt.eventually (hLoc i (m i) (hm i))
    filter_upwards [Filter.eventually_all.mpr hNear] with x hx
    simp only [hx]

end Langlands.BaseChange
