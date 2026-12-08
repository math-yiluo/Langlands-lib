import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalFactorization
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalRealGKModule
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof

/-! # Discrete decomposition of Harris automorphic forms of a positive real character

See `HarrisAutomorphicCharacterSpectralDecomposition.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj InnerProductSpace
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory _root_.Algebra

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.GroupScheme Langlands.Global Langlands.Archimedean KottwitzReal
open Langlands.Automorphic.PlaceComponent RestrictionSplitCentre
open AlgebraInvolution Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors
  InfiniteAdelicGroupPoints

attribute [local instance 100] LieRing.ofAssociativeRing

section Tensor

variable {W X Y M M' : Type} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid X] [Module ℂ X]
  [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid M] [Module ℂ M]
  [AddCommMonoid M'] [Module ℂ M']

private def transportTensorMap (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M) (Θ : M ≃ₗ[ℂ] M') :
    X ⊗[ℂ] Y →ₗ[ℂ] M' :=
  Θ.toLinearMap ∘ₗ Ξ ∘ₗ (e.symm.rTensor Y).toLinearMap

private theorem transportTensorMap_tmul (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M)
    (Θ : M ≃ₗ[ℂ] M') (w : W) (u : Y) :
    transportTensorMap e Ξ Θ (e w ⊗ₜ u) = Θ (Ξ (w ⊗ₜ u)) := by
  change Θ (Ξ (e.symm.rTensor Y (e w ⊗ₜ u))) = _
  rw [LinearEquiv.rTensor_tmul, e.symm_apply_apply]

private theorem transportTensorMap_injective (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M)
    (Θ : M ≃ₗ[ℂ] M') (hΞ : Function.Injective Ξ) :
    Function.Injective (transportTensorMap e Ξ Θ) :=
  Θ.injective.comp (hΞ.comp (e.symm.rTensor Y).injective)

private theorem range_transportTensorMap (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M)
    (Θ : M ≃ₗ[ℂ] M') :
    LinearMap.range (transportTensorMap e Ξ Θ) = (LinearMap.range Ξ).map Θ.toLinearMap := by
  have hrange : LinearMap.range (e.symm.rTensor Y).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (e.symm.rTensor Y).surjective
  rw [transportTensorMap, LinearMap.range_comp, LinearMap.range_comp, hrange, Submodule.map_top]

/-- Transport a first-factor intertwining identity after multiplying the operator by `a` and
adding `b` times the identity on both sides. -/
private theorem transportTensorMap_rTensor (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M)
    (Θ : M ≃ₗ[ℂ] M') (a b : ℂ)
    (α : Module.End ℂ W) (α' : Module.End ℂ X) (β : Module.End ℂ M) (β' : Module.End ℂ M')
    (he : ∀ w, α' (e w) = e (a • α w + b • w))
    (hΞ : Ξ ∘ₗ α.rTensor Y = β ∘ₗ Ξ)
    (hΘ : ∀ f, β' (Θ f) = Θ (a • β f + b • f)) :
    transportTensorMap e Ξ Θ ∘ₗ α'.rTensor Y = β' ∘ₗ transportTensorMap e Ξ Θ := by
  apply TensorProduct.ext'
  intro x u
  obtain ⟨w, rfl⟩ := e.surjective x
  have h := LinearMap.congr_fun hΞ (w ⊗ₜ u)
  change Ξ (α w ⊗ₜ u) = β (Ξ (w ⊗ₜ u)) at h
  change transportTensorMap e Ξ Θ (α' (e w) ⊗ₜ u) =
    β' (transportTensorMap e Ξ Θ (e w ⊗ₜ u))
  rw [he, transportTensorMap_tmul, transportTensorMap_tmul, hΘ, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul' a (α w) u, ← TensorProduct.smul_tmul' b w u,
    map_add, map_smul, map_smul, h]

/-- Transport a second-factor intertwining identity after multiplying both actions by `a`. -/
private theorem transportTensorMap_lTensor (e : W ≃ₗ[ℂ] X) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] M)
    (Θ : M ≃ₗ[ℂ] M') (a : ℂ)
    (τ : Module.End ℂ Y) (β : Module.End ℂ M) (β' : Module.End ℂ M')
    (hΞ : Ξ ∘ₗ τ.lTensor W = β ∘ₗ Ξ)
    (hΘ : ∀ f, β' (Θ f) = a • Θ (β f)) :
    transportTensorMap e Ξ Θ ∘ₗ (a • τ).lTensor X = β' ∘ₗ transportTensorMap e Ξ Θ := by
  apply TensorProduct.ext'
  intro x u
  obtain ⟨w, rfl⟩ := e.surjective x
  have h := LinearMap.congr_fun hΞ (w ⊗ₜ u)
  change Ξ (w ⊗ₜ τ u) = β (Ξ (w ⊗ₜ u)) at h
  change transportTensorMap e Ξ Θ (e w ⊗ₜ (a • τ u)) =
    β' (transportTensorMap e Ξ Θ (e w ⊗ₜ u))
  rw [TensorProduct.tmul_smul, map_smul, transportTensorMap_tmul, transportTensorMap_tmul, h, hΘ]

end Tensor

private theorem isInternal_map_equiv {T M M' : Type} [AddCommMonoid M] [Module ℂ M]
    [AddCommGroup M'] [Module ℂ M'] (e : M ≃ₗ[ℂ] M') (N : T → Submodule ℂ M)
    (hN : DirectSum.IsInternal N) :
    DirectSum.IsInternal (fun t => (N t).map e.toLinearMap) := by
  have hind := e.toLinearMap.iSupIndep_map e.injective hN.submodule_iSupIndep
  have htop : (⨆ t, (N t).map e.toLinearMap) = ⊤ := by
    rw [← Submodule.map_iSup, hN.submodule_iSup_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

private theorem isInternal_of_isEmpty {T M : Type} [IsEmpty T] [AddCommGroup M]
    [Module ℂ M] [Subsingleton M] (N : T → Submodule ℂ M) : DirectSum.IsInternal N :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun t => isEmptyElim t) (Subsingleton.elim _ _)

private theorem exists_internal_family {T M : Type} {S : Type*} [AddCommMonoid M] [Module ℂ M]
    (N : T → Submodule ℂ M) (image : S → Submodule ℂ M) (hN : DirectSum.IsInternal N)
    (hS : ∀ t, ∃ s, image s = N t) :
    ∃ F : T → S, DirectSum.IsInternal (fun t => image (F t)) := by
  choose F hF using hS
  exact ⟨F, (funext hF).symm ▸ hN⟩

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "GG" => D.rationalGroupScheme
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "z₊" => D.positiveRealScalarStabilizer C
local notation "Forms" => D.automorphicCharacterForms C z₊
local notation "ρA" => fun χ => D.automorphicCharacterKAction C z₊ χ
  (D.positiveRealScalarStabilizer_commute C)
local notation "πA" => fun χ => D.automorphicCharacterLieAction C z₊ χ
  (D.positiveRealScalarStabilizer_ad C)
local notation "σA" => D.automorphicCharacterFiniteAction C z₊
local notation "ℋ" => RealRepresentation.{0, 0, 0, 0} D C

/-- The data attached to a single occurrence, expressed in the prescribed character space. -/
private structure CharacterSummand (χ₀ : positiveRealScalars →* ℂˣ) where
  real : ℋ
  multiplicity : Type
  /-- The additive group on the space of the finite adelic representation. -/
  [addCommGroup : AddCommGroup multiplicity]
  /-- The complex module structure on the space of the finite adelic representation. -/
  [module : Module ℂ multiplicity]
  finiteAction : Representation ℂ Gf multiplicity
  embedding : real.finitePart.toSubmodule ⊗[ℂ] multiplicity →ₗ[ℂ] Forms χ₀
  unitary : real.IsUnitaryOnNormOne
  centralCharacter : ∃ ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ,
    HasCentralCharacter D.rationalInvolution real.linearAction ω
  admissible : Langlands.IsAdmissible finiteAction
  irreducible : finiteAction.IsIrreducible
  injective_embedding : Function.Injective embedding
  compact_intertwines (k : K∞) :
    embedding ∘ₗ (real.compactAction k).rTensor multiplicity = ρA χ₀ k ∘ₗ embedding
  lie_intertwines (X : 𝔤) :
    embedding ∘ₗ (real.lie X).rTensor multiplicity = πA χ₀ X ∘ₗ embedding
  finite_intertwines (g : Gf) :
    embedding ∘ₗ (finiteAction g).lTensor real.finitePart.toSubmodule = σA χ₀ g ∘ₗ embedding

private def CharacterSummand.image {χ₀ : positiveRealScalars →* ℂˣ}
    (S : CharacterSummand D C χ₀) : Submodule ℂ (Forms χ₀) :=
  letI := S.addCommGroup
  letI := S.module
  LinearMap.range S.embedding

private theorem exists_decomposition_of_eq_bot (χ₀ : positiveRealScalars →* ℂˣ)
    (hzero : Forms χ₀ = ⊥) :
    ∃ (T : Type) (S : T → CharacterSummand D C χ₀),
      DirectSum.IsInternal (fun t => (S t).image D C) := by
  let : Subsingleton (Forms χ₀) :=
    ⟨fun x y => Subtype.ext
      (((Forms χ₀).eq_bot_iff.mp hzero x.1 x.2).trans
        ((Forms χ₀).eq_bot_iff.mp hzero y.1 y.2).symm)⟩
  refine ⟨Empty, fun t => t.elim, ?_⟩
  exact isInternal_of_isEmpty (M := Forms χ₀) _

section Realization

variable [IsScalarTower ℚ F A]

private def finiteMultiplierCharacter (s : ℂ) : Gf →* ℂˣ :=
  (D.multiplierCpowOnPoints s).comp (MonoidHom.inr _ _)

omit [IsScalarTower E F A] in
private theorem isOpen_ker_finiteMultiplierCharacter (s : ℂ) :
    IsOpen ((finiteMultiplierCharacter D s).ker : Set Gf) := by
  have := D.finite_rat
  obtain ⟨L, hL⟩ := D.exists_open_finite_multiplierCpowOnPoints s
  exact Subgroup.isOpen_mono (H₁ := L.toSubgroup) (fun g hg => hL g hg) L.isOpen

variable (hD : D.IsDivision) {d N : ℕ}
  (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

local notation "Kinf" => K₀.comap (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom
local notation "μ₀" => canonicalMeasure ℚ GG
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ GG hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "S₀" => canonicalFullAEL2CuspidalSubmodule ℚ GG centralSplitTorusCharacter hPD hG

section Occurrence

variable (s : ℂ) (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
  (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
    (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V)
  (W : Submodule ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1))
  (hWV : W ≤ V.comap (D.cuspidalL2Map C hD hsmooth
    (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
    hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le))
  (hW : Automorphic.PlaceComponent.IsIrreducible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf)
    (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
      (D.positiveRealScalarStabilizer_ad C)) W)
  (hWadm : Automorphic.PlaceComponent.IsAdmissible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf) W)

local notation "P" => D.cuspidalRealRepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  s V hV W hWV hW hWadm
local notation "Γ∞" => D.cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  s V hV W hWV hW hWadm
local notation "κW" => restrictCompact hW.2.1
local notation "πW" => restrictLie hW.2.1

private def finiteVectorEquiv : W ≃ₗ[ℂ] (P).finitePart.toSubmodule :=
  LinearEquiv.ofBijective Γ∞
    (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW
      hWadm)

local notation "eW" => finiteVectorEquiv D C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm

private theorem finiteVectorEquiv_compactAction (k : K∞) (k' : Kinf)
    (hk' : ∀ f : Forms 1, ρA 1 k f = κ₁ k' f) (w : W) :
    (P).compactAction k (eW w) = eW ((D.multiplierCpowReal s k : ℂ) • κW k' w) := by
  have h := D.cuspidalRealAction_cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
    s V hV W hWV hW hWadm k w
  refine h.trans (congrArg Γ∞ (Subtype.ext ?_))
  exact congrArg (fun f : Forms 1 => (D.multiplierCpowReal s k : ℂ) • f) (hk' w)

private theorem finiteVectorEquiv_lie (X : 𝔤) (w : W) :
    (P).lie X (eW w) = eW (πW X w + D.multiplierCpowLieCharacter C s X • w) :=
  D.cuspidalFiniteLie_cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
    s V hV W hWV hW hWadm X w

include V hV hWV hWadm in
private theorem exists_characterSummand (χ₀ : positiveRealScalars →* ℂˣ)
    (hχ : ∀ r, χ₀ r = (1 : positiveRealScalars →* ℂˣ) r *
      CentralSimpleUnitaryData.positiveRealCpow s r)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ Gf Y) (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] Forms 1)
    (hΞ : Function.Injective Ξ) (hτirr : τ.IsIrreducible) (hτadm : Langlands.IsAdmissible τ)
    (hΞK : ∀ k : Kinf, Ξ ∘ₗ (κW k).rTensor Y = κ₁ k ∘ₗ Ξ)
    (hΞLie : ∀ X : 𝔤, Ξ ∘ₗ (πW X).rTensor Y = πA 1 X ∘ₗ Ξ)
    (hΞf : ∀ g : Gf, Ξ ∘ₗ (τ g).lTensor W = σA 1 g ∘ₗ Ξ) :
    ∃ S : CharacterSummand D C χ₀, S.image D C =
      (LinearMap.range Ξ).map (D.multiplierCpowCharacterTwist C s 1 χ₀ hχ).toLinearMap := by
  let Θ := D.multiplierCpowCharacterTwist C s 1 χ₀ hχ
  let ηf := finiteMultiplierCharacter D s
  refine ⟨{
    real := P
    multiplicity := Y
    addCommGroup := inferInstance
    module := inferInstance
    finiteAction := Langlands.twist ηf τ
    embedding := transportTensorMap eW Ξ Θ
    unitary := ?_
    centralCharacter := ?_
    admissible := (Langlands.isAdmissible_twist_iff ηf τ
      (isOpen_ker_finiteMultiplierCharacter D s)).2 hτadm
    irreducible := (Langlands.isIrreducible_twist_iff ηf τ).2 hτirr
    injective_embedding := transportTensorMap_injective eW Ξ Θ hΞ
    compact_intertwines := ?_
    lie_intertwines := ?_
    finite_intertwines := ?_ }, ?_⟩
  · intro g x y
    exact D.inner_cuspidalRealAction_normOne C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      s V hV W hWV hW hWadm g.property x y
  · exact D.exists_centralCharacter_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      s V hV W hWV hW hWadm
  · intro k
    obtain ⟨k', hk'⟩ := D.exists_cuspidalKAction_eq C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k
    let a : ℂ := D.multiplierCpowReal s k
    have he (w : W) : (P).compactAction k (eW w) = eW (a • κW k' w + (0 : ℂ) • w) := by
      simpa only [zero_smul, add_zero, a] using
        finiteVectorEquiv_compactAction D C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
          s V hV W hWV hW hWadm k k' hk' w
    have hΘ (f : Forms 1) : ρA χ₀ k (Θ f) = Θ (a • κ₁ k' f + (0 : ℂ) • f) := by
      rw [zero_smul, add_zero, map_smul, ← hk' f]
      exact D.multiplierCpowCharacterTwist_kAction C s hχ k f
    exact transportTensorMap_rTensor eW Ξ Θ a 0 (κW k') ((P).compactAction k)
      (κ₁ k') (ρA χ₀ k) he (hΞK k') hΘ
  · intro X
    let b := D.multiplierCpowLieCharacter C s X
    have he (w : W) : (P).lie X (eW w) = eW ((1 : ℂ) • πW X w + b • w) := by
      simpa only [one_smul, b] using
        finiteVectorEquiv_lie D C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
          s V hV W hWV hW hWadm X w
    have hΘ (f : Forms 1) : πA χ₀ X (Θ f) = Θ ((1 : ℂ) • πA 1 X f + b • f) := by
      simpa only [one_smul, b] using D.multiplierCpowCharacterTwist_lie C s hχ X f
    exact transportTensorMap_rTensor eW Ξ Θ 1 b (πW X) ((P).lie X)
      (πA 1 X) (πA χ₀ X) he (hΞLie X) hΘ
  · intro g
    exact transportTensorMap_lTensor eW Ξ Θ (ηf g : ℂ) (τ g) (σA 1 g) (σA χ₀ g)
      (hΞf g) (D.multiplierCpowCharacterTwist_finiteAction C s hχ g)
  · exact range_transportTensorMap eW Ξ Θ

end Occurrence

private theorem exists_characterSummand_of_occurrence (χ₀ : positiveRealScalars →* ℂˣ) (s : ℂ)
    (hχ : ∀ r, χ₀ r = (1 : positiveRealScalars →* ℂˣ) r *
      CentralSimpleUnitaryData.positiveRealCpow s r)
    (V : Submodule ℂ (Lp ℂ 2 μ₀))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) V)
    (hVS : V ≤ S₀) (hMne : V.comap Φ₁ ≠ ⊥)
    (hMs : Automorphic.PlaceComponent.IsStable (V := Forms 1) κ₁ (πA 1) (V.comap Φ₁))
    (hMf : ∀ g : Gf, ∀ f ∈ V.comap Φ₁, σA 1 g f ∈ V.comap Φ₁)
    (hirr : ∀ M : Submodule ℂ (Forms 1), M ≤ V.comap Φ₁ →
      Automorphic.PlaceComponent.IsStable (V := Forms 1) κ₁ (πA 1) M →
      (∀ g : Gf, ∀ f ∈ M, σA 1 g f ∈ M) → M = ⊥ ∨ M = V.comap Φ₁) :
    ∃ S : CharacterSummand D C χ₀, S.image D C =
      (V.comap Φ₁).map (D.multiplierCpowCharacterTwist C s 1 χ₀ hχ).toLinearMap := by
  obtain ⟨W, hW, hWV, hWadm, Y, addY, moduleY, τ, Ξ, _, hΞ, hrange, hτirr, hτadm, hΞK,
      hΞLie, hΞf⟩ :=
    D.exists_cuspidalTensorFactorization C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      V hV hVS hMne hMs hMf hirr
  let := addY
  let := moduleY
  obtain ⟨S, hS⟩ :=
    exists_characterSummand D C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      s V hV W hWV hW hWadm χ₀ hχ τ Ξ hΞ hτirr hτadm hΞK hΞLie hΞf
  exact ⟨S, hS.trans (congrArg (fun M : Submodule ℂ (Forms 1) =>
    M.map (D.multiplierCpowCharacterTwist C s 1 χ₀ hχ).toLinearMap) hrange)⟩

include hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf in
private theorem exists_characterDecomposition (χ₀ : positiveRealScalars →* ℂˣ) (s : ℂ)
    (hχ : ∀ r, χ₀ r = (1 : positiveRealScalars →* ℂˣ) r *
      CentralSimpleUnitaryData.positiveRealCpow s r) :
    ∃ (T : Type) (S : T → CharacterSummand D C χ₀),
      DirectSum.IsInternal (fun t => (S t).image D C) := by
  let Θ := D.multiplierCpowCharacterTwist C s 1 χ₀ hχ
  obtain ⟨T, V, h⟩ :=
    D.exists_cuspidalDecomposition C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  let M : T → Submodule ℂ (Forms 1) := fun t => (V t).comap Φ₁
  have hInternal : DirectSum.IsInternal M := h.2.2.2.1
  have hmap := isInternal_map_equiv (M' := Forms χ₀) Θ M hInternal
  have hV := h.1
  obtain ⟨hMne, hK, hLie, hf, hirr⟩ := h.2.2.2.2
  have hpiece (t : T) : ∃ S : CharacterSummand D C χ₀,
      S.image D C = (M t).map Θ.toLinearMap := by
    have ht := hV t
    have ho := exists_characterSummand_of_occurrence D C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      χ₀ s hχ (V t) ht.1 ht.2 (hMne t) ⟨hK t, hLie t⟩ (hf t)
      (fun N hNV hNs hNf => hirr t N hNV hNs.1 hNs.2 hNf)
    exact ho
  exact ⟨T, exists_internal_family _ (fun S : CharacterSummand D C χ₀ => S.image D C)
    hmap hpiece⟩

omit [IsScalarTower E F A] in
set_option maxHeartbeats 800000 in
private theorem matrixRank_pos (rho : MatrixRepresentation GG (Fin N))
    (hrho : IsClosedSubgroup rho) : 0 < N := by
  by_contra! h
  have hN : N = 0 := by omega
  subst N
  let : IsClosedImmersion rho.hom.hom.left := hrho
  let : Mono rho.hom.hom := Over.mono_of_mono_left _
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
  let a := D.realScalar 2 (by norm_num)
  have ha : e.symm a = e.symm 1 := rho.pointMatrix_injective _ (Subsingleton.elim _ _)
  have he : a = 1 := e.symm.injective ha
  have hν := congrArg (fun x : D.rationalInvolution.Points ℝ =>
    (((D.rationalInvolution.baseChange ℝ).multiplier x : ℝˣ) : ℝ)) he
  change (2 : ℝ) ^ 2 = 1 at hν
  norm_num at hν

end Realization

/-- The Harris forms with a fixed positive real central character are the internal sum
of the indicated real and finite adelic tensor products. -/
theorem harrisAutomorphicCharacterSpectralDecomposition :
    HarrisAutomorphicCharacterSpectralDecompositionStatement D C := by
  intro hD χ₀
  have hdecomp : ∃ (T : Type) (S : T → CharacterSummand D C χ₀),
      DirectSum.IsInternal (fun t => (S t).image D C) := by
    by_cases hzero : Forms χ₀ = ⊥
    · exact exists_decomposition_of_eq_bot D C χ₀ hzero
    let : IsScalarTower ℚ F A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    obtain ⟨s, hs⟩ := D.exists_positiveRealCpow_of_ne_bot C hzero
    have hχ r : χ₀ r = (1 : positiveRealScalars →* ℂˣ) r *
        CentralSimpleUnitaryData.positiveRealCpow s r := by
      simpa only [MonoidHom.one_apply, one_mul] using hs r
    have hG := D.rationalGroupScheme_isConnectedReductive C
    obtain ⟨d, hsmooth⟩ := hG.exists_smoothOfRelativeDimension
    let : Smooth (GG).X.hom := hG.smooth
    obtain ⟨N, rho, hrho⟩ := affineLinearEmbeddingStatement ℚ GG hG.isAffineHom inferInstance
    obtain ⟨K₀, hK₀, hK₀inf⟩ := D.exists_maximalCompact_infiniteRealMaximalCompact C
    exact exists_characterDecomposition D C hD hsmooth rho parabolicDynamic hG hrho
      (matrixRank_pos D rho hrho) hK₀ hK₀inf χ₀ s hχ
  obtain ⟨T, S, hInternal⟩ := hdecomp
  refine ⟨T, fun t => (S t).real, fun t => (S t).multiplicity, fun t => (S t).addCommGroup,
    fun t => (S t).module, fun t => (S t).finiteAction, fun t => (S t).embedding, ?_, ?_⟩
  · intro t
    exact ⟨(S t).unitary, (S t).centralCharacter, (S t).admissible, (S t).irreducible,
      (S t).injective_embedding, (S t).compact_intertwines, (S t).lie_intertwines,
      (S t).finite_intertwines⟩
  · exact hInternal

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
