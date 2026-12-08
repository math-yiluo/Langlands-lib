import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition
import Langlands.Automorphic.PlaceComponentFiniteActionFactorization

/-! # Tensor factorization of the irreducible pieces of the forms of trivial positive real
character

See `SimilitudeAutomorphicCuspidalFactorization.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

section Factorization

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

set_option quotPrecheck false

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1
local notation "Kinf" =>
  K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "hcalc₀" => adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "C₁" => (canonicalCuspidalFormL2Image ℚ D.rationalGroupScheme
  centralSplitTorusCharacter
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom) rho hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) hPD hG hrho
  hK₀.isMaximalCompact_comap_ofInfinite hN).toSubmodule
local notation "R₀" => canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG


local notation "Fn₀" => canonicalL2FiniteSubmodule (F := ℚ) (G := D.rationalGroupScheme) hG K₀
local notation "S₀" => canonicalFullAEL2CuspidalSubmodule ℚ D.rationalGroupScheme
  centralSplitTorusCharacter hPD hG
local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "πA" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_ad C)
local notation "σA" => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1
local notation "ρL" => ((canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter
  hG).comp (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom).comp
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom).subtype

/-! ### Local finiteness and weak continuity of `K_∞` on forms -/

/-- Every form of trivial positive real character lies in a finite-dimensional
`K_∞`-stable subspace: the preimage under `Φ` of the `K_∞`-orbit span of `Φ φ`. -/
theorem isLocallyFinite_cuspidalKAction :
    Automorphic.PlaceComponent.IsLocallyFinite (V := Forms₁) κ₁ := by
  intro φ
  have inj := D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  have hfinite : Module.Finite ℂ (FiniteVectors.orbitSpan ρL (Φ₁ φ)) :=
    (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2.1
  refine ⟨(FiniteVectors.orbitSpan ρL (Φ₁ φ)).comap Φ₁, ?_,
    FiniteVectors.self_mem_orbitSpan _ _, fun k ψ hψ => ?_⟩
  · exact Module.Finite.of_injective
      ((Φ₁).restrict (p := (FiniteVectors.orbitSpan ρL (Φ₁ φ)).comap Φ₁)
        (q := FiniteVectors.orbitSpan ρL (Φ₁ φ)) fun x hx => hx)
      fun a b h => Subtype.ext (inj (congrArg Subtype.val h))
  · change Φ₁ (κ₁ k ψ) ∈ FiniteVectors.orbitSpan ρL (Φ₁ φ)
    rw [D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    exact (FiniteVectors.orbitSubrepresentation ρL (Φ₁ φ)).apply_mem_toSubmodule k hψ

/-- Every linear form of every `K_∞`-orbit of forms is continuous. -/
theorem isWeaklyContinuous_cuspidalKAction :
    Automorphic.PlaceComponent.IsWeaklyContinuous (V := Forms₁) κ₁ := by
  intro ℓ φ
  obtain ⟨E, hE, hφE, hEs⟩ :=
    D.isLocallyFinite_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ
  have inj := D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  let e : E ≃ₗ[ℂ] E.map Φ₁ := Submodule.equivMapOfInjective Φ₁ inj E
  have : FiniteDimensional ℂ (E.map Φ₁) := Module.Finite.equiv e
  let L : E.map Φ₁ →ₗ[ℂ] ℂ := ℓ ∘ₗ E.subtype ∘ₗ e.symm.toLinearMap
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have horb : Continuous fun k : Kinf =>
      R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) (Φ₁ φ) :=
    (continuous_canonicalL2RightAction_orbit hG (Φ₁ φ)).comp
      ((AdelicGroupPoints.ofInfinite ℚ GG).continuous.comp continuous_subtype_val)
  have hmem (k : Kinf) : R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) (Φ₁ φ) ∈ E.map Φ₁ :=
    ⟨κ₁ k φ, hEs k φ hφE,
      D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k φ⟩
  have heq : (fun k : Kinf => ℓ (κ₁ k φ)) = fun k => L ⟨_, hmem k⟩ := by
    funext k
    have h1 : e.symm ⟨_, hmem k⟩ = ⟨κ₁ k φ, hEs k φ hφE⟩ := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k
        φ).symm
    change ℓ (κ₁ k φ) = ℓ ((e.symm ⟨_, hmem k⟩ : E) : Forms₁)
    rw [h1]
  rw [heq]
  exact hL.comp (horb.subtype_mk hmem)

/-! ### Admissibility at every finite level -/

set_option maxHeartbeats 1000000 in
/-- For an irreducible occurrence `V` in the cuspidal spectrum and an open subgroup `U` of
`GG(𝔸_f)`, the `U`-fixed forms whose image under `Φ` lies in `V` are `K_∞`-admissible. -/
theorem isAdmissible_inf_fixedVectors (V : Submodule ℂ (Lp ℂ 2 μ₀))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) V)
    (hVS : V ≤ S₀) (U : Subgroup D.rationalInvolution.FiniteAdelicPoints)
    (hU : IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints)) :
    Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁
      (Automorphic.PlaceComponent.levelPart (V := Forms₁) σA (V.comap Φ₁) U) := by
  intro m τ _
  have inj := D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  let Lf : Subgroup (FiniteAdelicGroupPoints ℚ GG) :=
    U.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
  have hLf : IsOpen (Lf : Set (FiniteAdelicGroupPoints ℚ GG)) :=
    hU.preimage D.finiteAdelicPointsContinuousEquiv.continuous
  obtain ⟨Aj, hAfin, hAmem⟩ := adelicL2CuspidalJointAdmissibility ℚ GG hPD hG K₀ hK₀ rho hN
    hrho hsmooth V hV hVS Lf hLf m τ
  let I := Automorphic.PlaceComponent.intertwiners (V := Forms₁) κ₁
    (Automorphic.PlaceComponent.levelPart (V := Forms₁) σA (V.comap Φ₁) U) m τ
  have hI (T : I) := (Automorphic.PlaceComponent.mem_intertwiners _ _ _ _ _).mp T.2
  let Θ : I →ₗ[ℂ] (Fin m → Lp ℂ 2 μ₀) :=
    LinearMap.pi fun i => Φ₁ ∘ₗ (LinearMap.applyₗ (Pi.single i (1 : ℂ))) ∘ₗ I.subtype
  have hΘ (T : I) (i : Fin m) :
      Θ T i = Φ₁ ((T : (Fin m → ℂ) →ₗ[ℂ] Forms₁) (Pi.single i 1)) := rfl
  have hΘi : Function.Injective Θ := by
    intro T T' h
    apply Subtype.ext
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    rw [Pi.basisFun_apply]
    apply inj
    rw [← hΘ, ← hΘ, h]
  have hsum (T : I) (v : Fin m → ℂ) : (T : (Fin m → ℂ) →ₗ[ℂ] Forms₁) v =
      ∑ j, v j • (T : (Fin m → ℂ) →ₗ[ℂ] Forms₁) (Pi.single j 1) := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin m)).sum_repr v]
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply]
  have hΘA (T : I) : Θ T ∈ Aj := by
    refine (hAmem (Θ T)).mpr ⟨fun i => ((hI T).1 (Pi.single i 1)).1, fun l hl i => ?_,
      fun k i => ?_⟩
    · rw [hΘ, D.cuspidalL2Map_finiteAction' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
      congr 1
      exact ((hI T).1 (Pi.single i 1)).2 ⟨_, hl⟩
    · rw [hΘ, ← D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf,
        ← (hI T).2 k (Pi.single i 1), hsum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hΘ, Matrix.mulVec_single_one]
      rfl
  exact Module.Finite.of_injective (Θ.codRestrict Aj hΘA)
    fun a b h => hΘi (congrArg Subtype.val h)

/-! ### Tensor factorization of an irreducible cuspidal occurrence -/

omit [IsScalarTower ℚ K A] in
/-- Every form of trivial positive real character is fixed by an open subgroup of
`GG(𝔸_f)`. -/
theorem exists_isOpen_automorphicCharacterFiniteAction_eq (φ : Forms₁) :
    ∃ U : Subgroup D.rationalInvolution.FiniteAdelicPoints,
      IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints) ∧ ∀ u ∈ U, σA u φ = φ := by
  obtain ⟨U, hU, hUφ⟩ := D.exists_isOpen_automorphicFiniteAction_eq C φ.1
  exact ⟨U, hU, fun u hu => Subtype.ext (hUφ u hu)⟩

set_option maxHeartbeats 1000000 in
/-- **Tensor factorization of an irreducible cuspidal occurrence.** Let `V` be an irreducible
occurrence in the cuspidal spectrum whose preimage `M = Φ⁻¹(V)` is nonzero, stable under `K_∞`,
`𝔤_ℂ` and `GG(𝔸_f)`, and has no other jointly stable subspaces than `0` and `M`. Then `M`
contains an irreducible admissible `(𝔤_ℂ, K_∞)`-module `W`, and there are an irreducible
admissible representation `τ` of `GG(𝔸_f)` on a nonzero space `Y` and an injective linear map
`Ξ : W ⊗ Y → Forms₁` with range `M`, intertwining `K_∞` and `𝔤_ℂ` on the first factor and
`GG(𝔸_f)` on the second. -/
theorem exists_cuspidalTensorFactorization (V : Submodule ℂ (Lp ℂ 2 μ₀))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) V)
    (hVS : V ≤ S₀) (hM0 : V.comap Φ₁ ≠ ⊥)
    (hMs : Automorphic.PlaceComponent.IsStable (V := Forms₁) κ₁ πA (V.comap Φ₁))
    (hMf : ∀ h : D.rationalInvolution.FiniteAdelicPoints, ∀ φ ∈ V.comap Φ₁,
      σA h φ ∈ V.comap Φ₁)
    (hirr : ∀ M : Submodule ℂ Forms₁, M ≤ V.comap Φ₁ →
      Automorphic.PlaceComponent.IsStable (V := Forms₁) κ₁ πA M →
      (∀ h : D.rationalInvolution.FiniteAdelicPoints, ∀ φ ∈ M, σA h φ ∈ M) →
      M = ⊥ ∨ M = V.comap Φ₁) :
    ∃ (W : Submodule ℂ Forms₁)
      (hW : Automorphic.PlaceComponent.IsIrreducible (V := Forms₁) κ₁ πA W),
      W ≤ V.comap Φ₁ ∧ Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁ W ∧
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
        (τ : Representation ℂ D.rationalInvolution.FiniteAdelicPoints Y)
        (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] Forms₁), Nontrivial Y ∧ Function.Injective Ξ ∧
        LinearMap.range Ξ = V.comap Φ₁ ∧ τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧
        (∀ k : Kinf,
          Ξ ∘ₗ (Automorphic.PlaceComponent.restrictCompact hW.2.1 k).rTensor Y = κ₁ k ∘ₗ Ξ) ∧
        (∀ x : D.complexLieAlgebra,
          Ξ ∘ₗ (Automorphic.PlaceComponent.restrictLie hW.2.1 x).rTensor Y = πA x ∘ₗ Ξ) ∧
        ∀ h : D.rationalInvolution.FiniteAdelicPoints, Ξ ∘ₗ (τ h).lTensor W = σA h ∘ₗ Ξ := by
  have : CompactSpace Kinf :=
    isCompact_iff_compactSpace.mp hK₀.isMaximalCompact_comap_ofInfinite.1
  have hfin := D.isLocallyFinite_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  have hweak := D.isWeaklyContinuous_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  have hσκ (h : D.rationalInvolution.FiniteAdelicPoints) (k : Kinf) (φ : Forms₁) :
      σA h (κ₁ k φ) = κ₁ k (σA h φ) :=
    D.cuspidalKAction_finiteAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k h φ
  have hσπ (h : D.rationalInvolution.FiniteAdelicPoints) (x : D.complexLieAlgebra)
      (φ : Forms₁) : σA h (πA x φ) = πA x (σA h φ) :=
    LinearMap.congr_fun (D.automorphicCharacterFiniteAction_commute_lie C
      (D.positiveRealScalarStabilizer C) 1 (D.positiveRealScalarStabilizer_ad C) h x) φ
  have hsm : ∀ φ ∈ V.comap Φ₁, Langlands.IsSmoothVector σA φ := by
    intro φ _
    obtain ⟨U, hU, hUφ⟩ := D.exists_isOpen_automorphicCharacterFiniteAction_eq C φ
    exact ⟨⟨U, hU⟩, fun u => hUφ u.1 u.2⟩
  have hadm (H : OpenSubgroup D.rationalInvolution.FiniteAdelicPoints) :=
    D.isAdmissible_inf_fixedVectors C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV
      hVS H.toSubgroup H.isOpen
  -- supplying `hadm` in the same application as the other hypotheses times out
  have key := Automorphic.PlaceComponent.exists_tensorFactorization_of_finiteAction
    (V := Forms₁) κ₁ πA σA (V.comap Φ₁) hfin hweak hM0 hMs hMf hσκ hσπ hirr hsm
  exact key hadm

end Factorization

end Langlands.Shimura.CentralSimpleUnitaryData
