import Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissible
import Langlands.Shimura.PEL.HarrisAutomorphicCharacterGrowth
import Langlands.Automorphic.GroupSchemeRationalHarishChandraFinitenessProof
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeActualDifferential

/-! # Proof of admissibility of Harris automorphic forms at a fixed level and infinitesimal
character -/

noncomputable section

open scoped CategoryTheory.MonObj
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.Algebra Langlands.Global Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Automorphic.PlaceComponent KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

/-- A linear map into `d`-tuples of functions, injective and with every coordinate in a
finite-dimensional subspace `P`, has finite-dimensional source. -/
theorem finiteDimensional_of_injective_forall_mem {M X : Type*} [AddCommMonoid M] [Module ℂ M]
    {d : ℕ} {P : Submodule ℂ (X → ℂ)} (hP : FiniteDimensional ℂ P)
    (Λ : M →ₗ[ℂ] (Fin d → X → ℂ)) (hinj : Function.Injective Λ)
    (hmem : ∀ m i, Λ m i ∈ P) : Module.Finite ℂ M := by
  let Λ' : M →ₗ[ℂ] (Fin d → P) :=
    { toFun := fun m i => ⟨Λ m i, hmem m i⟩
      map_add' := fun m m' => funext fun i => Subtype.ext (by simp)
      map_smul' := fun r m => funext fun i => Subtype.ext (by simp) }
  refine Module.Finite.of_injective Λ' fun m m' h => hinj ?_
  funext i
  exact congrArg Subtype.val (congrFun h i)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Admissibility at a fixed level and infinitesimal character.** For a division algebra `A`,
a subspace of `𝒜_χ₀` consisting of `J`-fixed forms on which the centre of `U(𝔤_ℂ)` acts by
scalars is admissible for `K_∞`. -/
theorem harrisAutomorphicLevelAdmissible : HarrisAutomorphicLevelAdmissibleStatement D C := by
  intro hdiv χ₀ J c W hW hJ hc d τ _hτ
  classical
  have := Langlands.Shimura.isScalarTower_rat F A
  -- the case without nonzero forms
  by_cases hW0 : ∃ φ₀ ∈ W, φ₀ ≠ 0
  swap
  · push Not at hW0
    have hbot : intertwiners (D.automorphicKAction C) W d τ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro T hT
      exact LinearMap.ext fun x => hW0 _ (hT.1 x)
    rw [hbot]
    infer_instance
  obtain ⟨φ₀, hφ₀W, hφ₀⟩ := hW0
  -- the group scheme and the data of Harish-Chandra's finiteness theorem
  have hG : IsConnectedReductive D.rationalGroupScheme :=
    D.rationalSimilitudes_connectedReductive C
  have : IsAffine D.rationalGroupScheme.X.left := hG.affineScheme
  have : IsAffineHom D.rationalGroupScheme.X.hom := hG.isAffineHom
  have : Smooth D.rationalGroupScheme.X.hom := hG.smooth
  have : ConnectedSpace D.rationalGroupScheme.X.left := hG.connectedSpace
  obtain ⟨m, ρ, hρ⟩ := Langlands.Plancherel.exists_isClosedSubgroup_fin_succ D.rationalGroupScheme
  obtain ⟨dim, hsmooth⟩ := hG.exists_smoothOfRelativeDimension
  have hcalc := adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth
  let L : OpenSubgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
    OpenSubgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
      D.finiteAdelicPointsContinuousEquiv.continuous J.openSubgroup
  obtain ⟨H, hH, a, ha⟩ :=
    CentralSimpleUnitaryData.exists_isMaximalCompact_archimedeanCentralizer_coset D C
  let χ := CentralSimpleUnitaryData.envelopingCenterCharacter c hφ₀ (hc φ₀ hφ₀W)
  let JI := RingHom.ker (χ.comp (D.centerEquiv C hsmooth).symm.toAlgHom)
  have hJI := CentralSimpleUnitaryData.finite_quotient_ker_algHom
    (χ.comp (D.centerEquiv C hsmooth).symm.toAlgHom)
  have hfin := rationalHarishChandraFiniteness_of_leviCenterRestriction
    parabolicLeviCenterRestriction ℚ D.rationalGroupScheme hG ρ hρ hsmooth hcalc L H hH JI hJI
    (CentralSimpleUnitaryData.matrixCoefficientSpace τ H a) inferInstance
  -- intertwiners embed into `d`-tuples of functions on the adelic points of the group scheme
  let Λ : intertwiners (D.automorphicKAction C) W d τ →ₗ[ℂ]
      (Fin d → AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) :=
    { toFun := fun T i g => ((T.1 (Pi.single i 1) : D.automorphicForms C) : D.AdelicPoints → ℂ)
        (D.adelicPointsContinuousEquiv g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Λ := by
    intro T T' h
    apply Subtype.ext
    refine (Pi.basisFun ℂ (Fin d)).ext fun i => ?_
    rw [Pi.basisFun_apply]
    apply Subtype.ext
    funext p
    have h' := congrFun (congrFun h i) (D.adelicPointsContinuousEquiv.symm p)
    simpa only [Λ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMulEquiv.apply_symm_apply] using h'
  refine finiteDimensional_of_injective_forall_mem hfin Λ hinj fun T i => ?_
  apply Submodule.subset_span
  obtain ⟨hTW, -⟩ := T.2
  let φ : D.automorphicForms C := T.1 (Pi.single i 1)
  have hφW : φ ∈ W := hTW _
  have hφJ : ∀ b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme, b ∈ L →
      ∀ g, (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv
        (g * AdelicGroupPoints.ofFinite ℚ _ b)) =
          (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g) :=
    fun b hb g => D.automorphicForm_mul_ofFinite C φ J (hJ φ hφW) b hb g
  refine ⟨D.isLeftInvariantUnder_automorphicForm C φ, ⟨?_, fun b => ?_, ⟨L.toSubgroup, L.isOpen,
    hφJ⟩⟩, ?_, hφJ, fun z hz b hf => ?_, fun g => ?_⟩
  · exact (D.continuous_automorphicForm C φ).comp D.adelicPointsContinuousEquiv.continuous
  · show functionInfiniteSlice ℚ D.rationalGroupScheme
      (fun g => (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g)) b ∈ _
    rw [D.functionInfiniteSlice_automorphicForm C φ b]
    exact (D.adelicSlice hsmooth (D.finiteAdelicPointsContinuousEquiv b)
      (D.automorphicToSmooth C φ)).2
  · exact D.hasModerateGrowthFunction_automorphicCharacterForm C hG hdiv ρ hρ (Nat.succ_pos m)
      ⟨φ, hW hφW⟩
  · exact D.plotSmoothCenterAction_automorphicForm C hsmooth hcalc φ χ (hc φ hφW) z hz b hf
  · exact CentralSimpleUnitaryData.mem_matrixCoefficientSpace τ H a ha T.1 T.2 _ g

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
