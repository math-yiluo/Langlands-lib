import Langlands.Automorphic.ArchimedeanFiniteTensorFactors
import Langlands.Shimura.Unitary.SimilitudeAutomorphicFactorization
import Langlands.Shimura.Unitary.SimilitudeAutomorphicJointRealization

/-! # Tensor factors of the finite vectors of a similitude summand -/

noncomputable section

open scoped CategoryTheory.MonObj TensorProduct
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.PlaceComponent

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_tensorEquiv_of_jointlyIrreducible
    {Kc K 𝔤 G Z F : Type} [Group Kc] [TopologicalSpace Kc]
    [Group K] [TopologicalSpace K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [Group G] [TopologicalSpace G] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
    (incl : Kc →* K) (hIncl : Continuous incl)
    {κ : Representation ℂ K Z} {dκ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ Z}
    {σ : Representation ℂ G Z} (Ψ : F →ₗ[ℂ] Z) (hΨi : Function.Injective Ψ)
    {W : Submodule ℂ Z} (hW : IsStable κ dκ W) (hW0 : W ≠ ⊥) (hWM : W ≤ Ψ.range)
    (hM : IsStable κ dκ Ψ.range)
    (hMf : ∀ g, ∀ z ∈ Ψ.range, σ g z ∈ Ψ.range)
    (hσκ : ∀ g k z, σ g (κ k z) = κ k (σ g z))
    (hσπ : ∀ g x z, σ g (dκ x z) = dκ x (σ g z))
    (hHyp : GKModuleDensity.Hyp (restrictCompact hW) (restrictLie hW))
    (hSmooth : ∀ z ∈ Ψ.range, IsSmoothVector σ z)
    (hAdm : ∀ U : OpenSubgroup G, IsAdmissible (κ.comp incl) (Ψ.range ⊓ fixedVectors σ U.toSubgroup))
    (hIrr : ∀ S : Submodule ℂ Z, S ≤ Ψ.range → IsStable (κ.comp incl) dκ S →
      (∀ g, ∀ z ∈ S, σ g z ∈ S) → S = ⊥ ∨ S = Ψ.range) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ G Y)
      (e : W ⊗[ℂ] Y ≃ₗ[ℂ] F),
      τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧
      (∀ k t, Ψ (e (((restrictCompact hW) k).rTensor Y t)) = κ k (Ψ (e t))) ∧
      (∀ x t, Ψ (e (((restrictLie hW) x).rTensor Y t)) = dκ x (Ψ (e t))) ∧
      (∀ g t, Ψ (e ((τ g).lTensor W t)) = σ g (Ψ (e t))) := by
  let ρ := restrictCompact hW
  let π := restrictLie hW
  let Y := multiplicity hW hM
  let : AddCommGroup Y := GKTensorEvaluation.gkTensorMultiplicityGroup (V := W) (W := Ψ.range)
    ρ π (restrictCompact hM) (restrictLie hM)
  let τ : Representation ℂ G Y := multiplicityAction hW hM hMf hσκ hσπ
  let Ξ : W ⊗[ℂ] Y →ₗ[ℂ] Z := tensorEvaluation hW hM
  have hΞi : Function.Injective Ξ := tensorEvaluation_injective hW hM hHyp
  have hΞM : Ξ.range ≤ Ψ.range := by
    rintro _ ⟨t, rfl⟩
    exact tensorEvaluation_mem hW hM t
  have hK := tensorEvaluation_compact hW hM
  have hL := tensorEvaluation_lie hW hM
  have hG := tensorEvaluation_finite hW hM hMf hσκ hσπ
  let : Nontrivial W := hHyp.irreducible.1
  let : Nontrivial Y := nontrivial_multiplicity hW hM hWM hW0
  have hKc (k : Kc) : Ξ ∘ₗ ((ρ.comp incl) k).rTensor Y = (κ.comp incl) k ∘ₗ Ξ := hK (incl k)
  obtain ⟨hRange, hFiniteIrreducible⟩ := range_eq_and_irreducible_of_tensor (X := W) (Y := Y)
    (ρ.comp incl) π τ (κ.comp incl) dκ σ Ψ.range Ξ hΞi hΞM hKc hL hG hIrr
  have hFinite (v : W) : FiniteVectors.IsFiniteVector (ρ.comp incl) v := by
    obtain ⟨S, hv, hS, hStable⟩ := hHyp.finite v
    exact (FiniteVectors.isFiniteVector_iff (ρ.comp incl) v).mpr
      ⟨⟨S, fun k w hw => hStable (incl k) w hw⟩, hS, hv⟩
  have hFiniteAdmissible : Langlands.IsAdmissible τ :=
    admissible_of_tensor (X := W) (Y := Y) (ρ.comp incl) τ (κ.comp incl) σ Ψ.range Ξ
      hΞi hΞM hKc hG hSmooth hAdm hFinite (fun v l => (hHyp.continuous v l).comp hIncl)
  let eΨ := LinearEquiv.ofInjective Ψ hΨi
  let a := (LinearEquiv.ofInjective Ξ hΞi).trans (LinearEquiv.ofEq _ _ hRange)
  let e := a.trans eΨ.symm
  have he (t : W ⊗[ℂ] Y) : Ψ (e t) = Ξ t :=
    congrArg Subtype.val (eΨ.apply_symm_apply (a t))
  refine ⟨Y, inferInstance, inferInstance, τ, e, hFiniteIrreducible, hFiniteAdmissible, ?_, ?_, ?_⟩
  · intro k t
    rw [he, he]
    exact LinearMap.congr_fun (hK k) t
  · intro x t
    rw [he, he]
    exact LinearMap.congr_fun (hL x) t
  · intro g t
    rw [he, he]
    exact LinearMap.congr_fun (hG g) t

end Langlands.Automorphic.PlaceComponent

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Archimedean Langlands.Automorphic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- An irreducible archimedean factor and an irreducible finite factor, with an
equivariant isomorphism from their tensor product onto the realized space. -/
structure AutomorphicTensorFactors {F : Type} [AddCommGroup F] [Module ℂ F]
    (Ψ : F →ₗ[ℂ] D.automorphicForms C) where
  archimedean : Type
  [archimedeanAddCommGroup : AddCommGroup archimedean]
  [archimedeanModule : Module ℂ archimedean]
  compactAction : Representation ℂ (D.archimedeanCentralizer C) archimedean
  lieAction : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ archimedean
  isGKModule : (D.archimedeanPair C).IsGKModule compactAction lieAction
  archimedeanIrreducible : IsIrreducibleGKModule compactAction lieAction
  archimedeanAdmissible : IsAdmissibleGKModule compactAction
  finite : Type
  [finiteAddCommGroup : AddCommGroup finite]
  [finiteModule : Module ℂ finite]
  finiteAction : Representation ℂ D.rationalInvolution.FiniteAdelicPoints finite
  finiteIrreducible : finiteAction.IsIrreducible
  finiteAdmissible : Langlands.IsAdmissible finiteAction
  realization : archimedean ⊗[ℂ] finite ≃ₗ[ℂ] F
  intertwinesCompact : ∀ k t, Ψ (realization ((compactAction k).rTensor finite t)) =
    D.automorphicKAction C k (Ψ (realization t))
  intertwinesLie : ∀ x t, Ψ (realization ((lieAction x).rTensor finite t)) =
    D.automorphicLie C x (Ψ (realization t))
  intertwinesFinite : ∀ h t, Ψ (realization ((finiteAction h).lTensor archimedean t)) =
    D.automorphicFiniteAction C h (Ψ (realization t))

attribute [instance] AutomorphicTensorFactors.archimedeanAddCommGroup
  AutomorphicTensorFactors.archimedeanModule AutomorphicTensorFactors.finiteAddCommGroup
  AutomorphicTensorFactors.finiteModule

set_option maxHeartbeats 1500000 in
/-- The finite vectors of a joint similitude realization are the tensor product of its
archimedean submodule and the multiplicity space with the finite adelic action. -/
theorem JointAutomorphicFormsRealization.exists_tensorFactors
    {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
    {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
    {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
    {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
    {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
    (R : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V) :
    Nonempty (D.AutomorphicTensorFactors C R.toForms) := by
  obtain ⟨W, hWM, hWi, hWa⟩ := R.containsArchimedean
  have hW := hWi.2.1
  let ρ := PlaceComponent.restrictCompact hW
  let π := PlaceComponent.restrictLie hW
  have hGK := isGKModule_restrict hW
  have hHyp : GKModuleDensity.Hyp ρ π :=
    { irreducible := PlaceComponent.isIrreducibleGKModule_restrict hWi
      admissible := PlaceComponent.isAdmissibleGKModule_restrict hW hWa
      finite := fun v => ⟨FiniteVectors.orbitSpan _ v, FiniteVectors.self_mem_orbitSpan _ v,
        hGK.1 v, fun k _ h =>
          (FiniteVectors.orbitSubrepresentation _ v).apply_mem_toSubmodule k h⟩
      continuous := hGK.2.1 }
  have hσκ (h : D.rationalInvolution.FiniteAdelicPoints) (k : D.archimedeanCentralizer C)
      (φ : D.automorphicForms C) :
      D.automorphicFiniteAction C h (D.automorphicKAction C k φ) =
        D.automorphicKAction C k (D.automorphicFiniteAction C h φ) :=
    LinearMap.congr_fun (D.automorphicFiniteAction_automorphicKAction C h k) φ
  have hσπ := D.automorphicFiniteAction_automorphicLie_apply C
  let incl : D.archimedeanCompact C →* D.archimedeanCentralizer C :=
    Subgroup.inclusion fun _ hk => hk.1
  have hIncl : Continuous incl :=
    continuous_subtype_val.subtype_mk fun k : D.archimedeanCompact C => k.2.1
  have hSmooth (φ : D.automorphicForms C) :
      IsSmoothVector (D.automorphicFiniteAction C) φ := by
    obtain ⟨U, hU, hφ⟩ := D.exists_isOpen_automorphicFiniteAction_eq C φ
    exact ⟨⟨U, hU⟩, fun g => hφ g g.2⟩
  have hAdm (U : OpenSubgroup D.rationalInvolution.FiniteAdelicPoints) :
      PlaceComponent.IsAdmissible (D.compactKAction C)
        (R.toForms.range ⊓ fixedVectors (D.automorphicFiniteAction C) U.toSubgroup) := by
    have hEq : R.toForms.range ⊓ fixedVectors (D.automorphicFiniteAction C) U.toSubgroup =
        levelFixed R.toForms.range U.toSubgroup := by
      ext φ
      change (φ ∈ R.toForms.range ∧ ∀ g : U.toSubgroup, D.automorphicFiniteAction C g φ = φ) ↔
        (φ ∈ R.toForms.range ∧ ∀ g ∈ U.toSubgroup, D.automorphicFiniteAction C g φ = φ)
      exact and_congr_right fun _ => ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩
    rw [hEq]
    exact R.levelAdmissible U.toSubgroup U.isOpen
  obtain ⟨Y, addY, moduleY, τ, e, hI, hA, hK, hL, hF⟩ :=
    PlaceComponent.exists_tensorEquiv_of_jointlyIrreducible incl hIncl R.toForms R.injective
      hW hWi.1 hWM R.stable R.finiteStable hσκ hσπ hHyp (fun φ _ => hSmooth φ) hAdm
      R.jointlyIrreducible
  exact ⟨{
    archimedean := W
    archimedeanAddCommGroup := inferInstance
    archimedeanModule := inferInstance
    compactAction := ρ
    lieAction := π
    isGKModule := hGK
    archimedeanIrreducible := hHyp.irreducible
    archimedeanAdmissible := hHyp.admissible
    finite := Y
    finiteAddCommGroup := addY
    finiteModule := moduleY
    finiteAction := τ
    finiteIrreducible := hI
    finiteAdmissible := hA
    realization := e
    intertwinesCompact := hK
    intertwinesLie := hL
    intertwinesFinite := hF }⟩

end Langlands.Shimura.CentralSimpleUnitaryData
