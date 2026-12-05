import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides
import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactor
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.LinearAlgebra.IrreducibleRepresentationSpan

/-! # Kottwitz's (5.1)–(5.3) on the Harris CM tower from the two sides of (4.1)

This module proves `RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement` from the
geometric side `RightFrame.CMHarrisKottwitzLefschetzGeometricSideStatement`, the spectral side
`RightFrame.CMHarrisKottwitzSpectralSideStatement`, Kottwitz's archimedean factor
`KottwitzReal.HarrisArchimedeanFactorStatement` and the real test functions
`KottwitzReal.HarrisKottwitzRealTestsStatement` (Kottwitz, Invent. Math. 108 (1992), §§3–5).

* `AlgebraInvolution.AlgebraicRepresentation.isIrreducible_act_of_algebraicClosure`: an
  algebraic representation irreducible over `K̄` is irreducible over every algebraically closed
  extension of `K`.
* `RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement`: the implication
  from the two sides, the archimedean factor and the real test functions to the target, and
  `RightFrame.cmHarrisKottwitzMatchedHeckeFrobeniusTraceReduction`, its proof.

See `HarrisTaylorCMKottwitzTraceSidesReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false


namespace Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

variable {R : Type} [Field R] {B : Type*} [Ring B] [Algebra R B] {σ : AlgebraInvolution R B}
  {W : Type*} [AddCommGroup W] [Module R W] [FiniteDimensional R W]

/-- **Irreducibility over an algebraically closed extension.** An algebraic representation of
the similitude group of `σ` on a finite-dimensional `W` that is irreducible over the algebraic
closure `R̄` stays irreducible over every algebraically closed field `E ⊇ R`: by Burnside's
theorem the operators of `σ(R̄)` span `End(R̄ ⊗ W)`, and their images under an embedding
`R̄ → E` over `R` lie in the span of the operators of `σ(E)`. -/
theorem isIrreducible_act_of_algebraicClosure (ρ : σ.AlgebraicRepresentation W)
    (hρ : Representation.IsIrreducible
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act (AlgebraicClosure R))))
    (E : Type) [Field E] [Algebra R E] [IsAlgClosed E] :
    Representation.IsIrreducible
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act E)) := by
  let Kb := AlgebraicClosure R
  let ψ : Kb →ₐ[R] E := IsAlgClosed.lift
  let ρb := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act Kb)
  let ρE := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act E)
  let Φ : Kb ⊗[R] W →ₗ[R] E ⊗[R] W := ψ.toLinearMap.rTensor W
  have hΦsmul (c : Kb) (v : Kb ⊗[R] W) : Φ (c • v) = ψ c • Φ v := by
    induction v using TensorProduct.inductionOn with
    | tmul a w =>
      simp only [Φ, TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        smul_eq_mul, _root_.map_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hnat (g : σ.Points Kb) (v : Kb ⊗[R] W) :
      ρE (σ.pointsMap ψ g) (Φ v) = Φ (ρb g v) := ρ.naturality ψ g v
  have hspan : Submodule.span Kb (Set.range ρb) = ⊤ :=
    Langlands.LinearAlgebra.irreducibleRepresentationSpan_proof Kb (σ.Points Kb)
      (Kb ⊗[R] W) ρb hρ
  have key (T : Module.End Kb (Kb ⊗[R] W)) :
      ∃ L ∈ Submodule.span E (Set.range ρE), ∀ v, L (Φ v) = Φ (T v) := by
    have hT : T ∈ Submodule.span Kb (Set.range ρb) := hspan ▸ Submodule.mem_top
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨g, rfl⟩ := hT
      exact ⟨ρE (σ.pointsMap ψ g), Submodule.subset_span ⟨_, rfl⟩, hnat g⟩
    | zero => exact ⟨0, zero_mem _, fun v => by simp⟩
    | add T₁ T₂ _ _ h₁ h₂ =>
      obtain ⟨L₁, hL₁, e₁⟩ := h₁
      obtain ⟨L₂, hL₂, e₂⟩ := h₂
      exact ⟨L₁ + L₂, add_mem hL₁ hL₂, fun v => by
        rw [LinearMap.add_apply, LinearMap.add_apply, e₁, e₂, map_add]⟩
    | smul c T _ h =>
      obtain ⟨L, hL, e⟩ := h
      exact ⟨ψ c • L, Submodule.smul_mem _ _ hL, fun v => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, e, hΦsmul]⟩
  -- Nontriviality.
  have hKb : Nontrivial (Kb ⊗[R] W) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : (⊥ : Subrepresentation ρb) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
    exact bot_ne_top this
  have hW : 0 < Module.finrank R W := by
    rw [← Module.finrank_baseChange (R := Kb) (S := R)]
    exact Module.finrank_pos
  have hE : Nontrivial (E ⊗[R] W) := by
    apply Module.nontrivial_of_finrank_pos (R := E)
    rwa [Module.finrank_baseChange]
  have : Nontrivial (Subrepresentation ρE) :=
    ⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩
  refine ⟨fun S => or_iff_not_imp_left.mpr fun hS => ?_⟩
  have hS' : S.toSubmodule ≠ ⊥ := fun e => hS (Subrepresentation.toSubmodule_injective e)
  obtain ⟨x, hx, hx₀⟩ := S.toSubmodule.ne_bot_iff.mp hS'
  -- `S` is stable under the span of the operators.
  have hstable (L : Module.End E (E ⊗[R] W)) (hL : L ∈ Submodule.span E (Set.range ρE))
      (y : E ⊗[R] W) (hy : y ∈ S.toSubmodule) : L y ∈ S.toSubmodule := by
    induction hL using Submodule.span_induction with
    | mem L hL =>
      obtain ⟨g, rfl⟩ := hL
      exact S.apply_mem_toSubmodule g hy
    | zero => simp
    | add L₁ L₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul c L _ h => exact S.toSubmodule.smul_mem c h
  -- Coordinates of `x` in a basis coming from `W`.
  let bW := Module.finBasis R W
  let bE := Algebra.TensorProduct.basis E bW
  let bK := Algebra.TensorProduct.basis Kb bW
  obtain ⟨i₀, hi₀⟩ : ∃ i, bE.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx₀ (bE.repr.injective (by ext i; simp [hall i]))
  have hΦb (i : Fin (Module.finrank R W)) : Φ (bK i) = bE i := by
    simp [Φ, bK, bE, Algebra.TensorProduct.basis_apply]
  have hone (w : W) : (1 : E) ⊗ₜ[R] w ∈ S.toSubmodule := by
    let T : Module.End Kb (Kb ⊗[R] W) := (bK.coord i₀).smulRight ((1 : Kb) ⊗ₜ[R] w)
    obtain ⟨L, hL, hLΦ⟩ := key T
    have hLx : L x = bE.repr x i₀ • ((1 : E) ⊗ₜ[R] w) := by
      conv_lhs => rw [← bE.sum_repr x]
      rw [map_sum]
      simp_rw [map_smul, ← hΦb, hLΦ]
      rw [Finset.sum_eq_single i₀]
      · simp [T, Φ]
      · intro i _ hi
        simp [T, Module.Basis.coord_apply, hi]
      · simp
    have hmem := hstable L hL x hx
    rw [hLx] at hmem
    simpa [hi₀] using S.toSubmodule.smul_mem (bE.repr x i₀)⁻¹ hmem
  have hall (y : E ⊗[R] W) : y ∈ S.toSubmodule := by
    induction y using TensorProduct.inductionOn with
    | tmul a w =>
      have := S.toSubmodule.smul_mem a (hone w)
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    | add y z hy hz => exact add_mem hy hz
  apply top_unique
  intro y _
  exact hall y

end Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f


/-! ## The reduction -/

/-- **Kottwitz's (5.1)–(5.3) from the two sides of the trace formula.** The geometric side
`RightFrame.CMHarrisKottwitzLefschetzGeometricSideStatement`, the spectral side
`RightFrame.CMHarrisKottwitzSpectralSideStatement`, and, for every complex structure `K → ℂ` on
the coefficients, Kottwitz's archimedean factor `KottwitzReal.HarrisArchimedeanFactorStatement`
and the real test functions `KottwitzReal.HarrisKottwitzRealTestsStatement` together imply
`RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`. -/
def CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement : Prop :=
  CMHarrisKottwitzLefschetzGeometricSideStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U →
    CMHarrisKottwitzSpectralSideStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U →
    (∀ _ : _root_.Algebra K ℂ,
      KottwitzReal.HarrisArchimedeanFactorStatement.{0, 0, 0, 0, 0} D C ρ) →
    (∀ _ : _root_.Algebra K ℂ,
      KottwitzReal.HarrisKottwitzRealTestsStatement.{0, 0, 0, 0, 0} D C ρ) →
    CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U

/-- **The reduction.** `CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement` holds.

The real test functions supply, for a Haar measure `μ₁` on `G₁`, an average `f_∞` of `m`
pseudo-coefficients with Kottwitz's stable orbital integrals and with
`tr π_∞(f_∞) = ep(π_∞ ⊗ ξ) / N_∞`, `N_∞ = m · |π₀(G(ℝ)/Z(ℝ))|`, which is `n` by the
archimedean factor. With `ι : K_λ → ℂ`, the geometric side gives
`ι(Lef) = |ker¹(ℚ, G)| · T` and the spectral side `ι(∑ (-1)^i tr(h ∘ f_j)) = n · |ker¹(ℚ, G)| · T`
for the same geometric side `T` of (4.1); injectivity of `ι` gives the identity. -/
theorem cmHarrisKottwitzMatchedHeckeFrobeniusTraceReduction :
    CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U := by
  intro hgeom hspec hfactor hreal hdiv hn hρ s c
  obtain ⟨S, hS⟩ := hgeom hdiv hn hρ s c
  refine ⟨S, fun p₀ _ hp hunr c' Kaway hsplit θ j hj T B hB ℓ _ _ lam hℓ => ?_⟩
  let ι : FiniteCompletion K lam.1 →+* ℂ :=
    (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
  let : _root_.Algebra K ℂ := (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
  have hirr : KottwitzReal.IsIrreducibleCoefficient D ρ :=
    AlgebraInvolution.AlgebraicRepresentation.isIrreducible_act_of_algebraicClosure ρ hρ ℂ
  obtain ⟨-, hcc, χ, hχ, hμ⟩ := hreal _ hirr
  obtain ⟨μ₁, hμ₁⟩ := KottwitzReal.exists_isHaarMeasure_normOne D.rationalInvolution
  obtain ⟨-, m, packet, fInf, hm, hpw, hmem, hex, -, hSO, htr⟩ := hμ μ₁ hμ₁
  have hN : m * KottwitzReal.componentCount D.rationalInvolution = n :=
    hfactor _ hn hirr μ₁ hμ₁ χ m packet hχ hpw hmem hex
  obtain ⟨μH, hμH, Γ, hΓ⟩ :=
    hS p₀ hp hunr c' Kaway hsplit θ j hj T B hB ℓ lam hℓ ι χ μ₁ m fInf hχ hm hSO
  have hsp := hspec hdiv s c p₀ Kaway hsplit B.fj ℓ lam ι χ μ₁ m fInf
    (m * KottwitzReal.componentCount D.rationalInvolution) hχ hm (Nat.mul_pos hm hcc) hSO
    (fun P hP => (htr P hP).2) μH hμH Γ
  apply ι.injective
  rw [map_mul, map_natCast, hΓ, hsp, hN]
  ring

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
