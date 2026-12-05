import Langlands.Shimura.Unitary.ClozelFiniteScalarRestriction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicTensorFactors
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeLocalOccurrence

/-! # Projected unitary restriction of the tensor realization -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre AdelicGroupPoints
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
  (unitaryFiniteAdelicInclusion adelicPointsContinuousEquiv_unitary_ofFinite
    nonzero_finiteIntertwiningMap_of_tprod)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Uf" => FiniteAdelicGroupPoints ℚ U
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)

variable {D C} {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  (R : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V)

set_option maxHeartbeats 800000 in
include R in
/-- Finite adelic smoothness of the Hilbert-space vectors follows from the open
stabilizers of the realized automorphic forms. -/
theorem JointAutomorphicFormsRealization.isSmoothVector_finite
    (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
    IsSmoothVector ((canonicalL2RightAction ℚ G centralSplitTorusCharacter hG).comp
      (ofFinite ℚ G).toMonoidHom) w.val := by
  obtain ⟨L, hL, hw⟩ := D.exists_isOpen_automorphicFiniteAction_eq C (R.toForms w)
  let e := D.finiteAdelicPointsContinuousEquiv
  let L' := L.comap e.toMonoidHom
  refine ⟨⟨L', e.continuous.isOpen_preimage _ hL⟩, fun g => ?_⟩
  obtain ⟨y, hy, hΨ⟩ := R.finiteTransport (e g.val) w
  have hg : e g.val ∈ L := g.property
  have hEq : y = w := R.injective (hΨ.trans (hw (e g.val) hg))
  rw [hEq] at hy
  change canonicalL2BoundedRightAction hG (ofFinite ℚ G g.val) w.val = w.val
  rw [e.symm_apply_apply] at hy
  exact hy.symm

variable {ψ : AdelicGroupPoints ℚ S₀ →ₜ* ℂˣ} (hχ : V ≤ D.ClozelScalarL2 hG ψ)

include R in
/-- View the realized finite vectors in the smooth scalar-character component. -/
def JointAutomorphicFormsRealization.toFiniteScalar :
    ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.ClozelFiniteScalarL2 hG ψ :=
  LinearMap.codRestrict _ (V ⊓ canonicalL2FiniteSubmodule hG K₀).subtype fun w =>
    ⟨hχ w.2.1, R.isSmoothVector_finite w⟩

variable {R} (S : D.AutomorphicTensorFactors C R.toForms)

local notation "X" => S.archimedean
local notation "Y" => S.finite
local notation "τ" => S.finiteAction

set_option maxHeartbeats 1500000 in
/-- The finite tensor action on the realized vectors is the bounded right
translation on the Hilbert space. -/
theorem AutomorphicTensorFactors.realization_finite_apply
    (h : D.rationalInvolution.FiniteAdelicPoints) (t : X ⊗[ℂ] Y) :
    (S.realization ((τ h).lTensor X t)).val =
      canonicalL2BoundedRightAction hG
        (ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm h)) (S.realization t).val := by
  let w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) := S.realization t
  obtain ⟨y, hy, hΨ⟩ := R.finiteTransport h w
  have he : S.realization ((τ h).lTensor X t) = y :=
    R.injective ((S.intertwinesFinite h t).trans hΨ.symm)
  rw [he]
  exact hy

local notation "ιf" => unitaryFiniteAdelicInclusion D
local notation "ιa" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) (hD : D.IsDivision)
  [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]
  [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)] [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ i, i ≠ C.distinguished)
  (hψ : ∀ s, ‖(ψ s : ℂ)‖ = 1)
  (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU))
  (hT₀ : IsClosedIrreducible T₀)

local notation "P" => D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀

set_option maxHeartbeats 1500000 in
include hχ hD hpos hψ hT₀ in
/-- The projected restriction of the tensor realization is equivariant for the
finite adelic unitary group. -/
def AutomorphicTensorFactors.projectedUnitaryMap :
    (Representation.tprod (1 : Representation ℂ Uf X) (S.finiteAction.comp ιf)).IntertwiningMap
      (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom) where
  toLinearMap := LinearMap.codRestrict T₀.toSubmodule
    (P ∘ₗ R.toFiniteScalar hχ ∘ₗ S.realization.toLinearMap) fun _ =>
      D.clozelProjectedFiniteScalarRestriction_mem hG ψ hU hD C hpos hψ T₀ hT₀ _
  isIntertwining' u := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    let w := S.realization t
    let a := ιa (ofFinite ℚ U u)
    have ha : a = ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm (ιf u)) := by
      apply D.adelicPointsContinuousEquiv.injective
      rw [adelicPointsContinuousEquiv_unitary_ofFinite D,
        D.adelicPointsContinuousEquiv_ofFinite, ContinuousMulEquiv.apply_symm_apply]
    change P (R.toFiniteScalar hχ (S.realization ((τ (ιf u)).lTensor X t))) =
        canonicalL2RightAction ℚ U centralSplitTorusCharacter hU (ofFinite ℚ U u)
          (P (R.toFiniteScalar hχ w))
    have hy : R.toFiniteScalar hχ (S.realization ((τ (ιf u)).lTensor X t)) =
        ⟨canonicalL2RightAction ℚ G centralSplitTorusCharacter hG a w.val,
          D.mem_clozelFiniteScalarL2_unitaryTranslate hG ψ (ofFinite ℚ U u)
            (R.toFiniteScalar hχ w)⟩ := by
      apply Subtype.ext
      change (S.realization ((τ (ιf u)).lTensor X t)).val =
        canonicalL2BoundedRightAction hG a w.val
      rw [ha]
      exact S.realization_finite_apply (ιf u) t
    rw [hy]
    exact D.clozelProjectedFiniteScalarRestriction_unitaryTranslate hG ψ hU hD C hpos hψ T₀
      hT₀ (ofFinite ℚ U u) (R.toFiniteScalar hχ w)

set_option maxHeartbeats 800000 in
include hχ in
/-- Surjectivity of the tensor realization carries nonvanishing of the
projected restriction to the tensor product. -/
theorem AutomorphicTensorFactors.projectedUnitaryMap_ne_zero
    (w : D.ClozelFiniteScalarL2 hG ψ) (hwV : w.val ∈ V)
    (hwK : IsCanonicalL2FiniteVector hG K₀ w.val) (hw : P w ≠ 0) :
    S.projectedUnitaryMap hχ hU hD hpos hψ T₀ hT₀ ≠ 0 := by
  intro hf
  let w' : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) :=
    ⟨w.val, hwV, (mem_canonicalL2FiniteSubmodule hG K₀ w.val).mpr hwK⟩
  have hx := congrArg Subtype.val (DFunLike.congr_fun hf (S.realization.symm w'))
  change P (R.toFiniteScalar hχ (S.realization (S.realization.symm w'))) = 0 at hx
  rw [LinearEquiv.apply_symm_apply] at hx
  have hw' : R.toFiniteScalar hχ w' = w := Subtype.ext rfl
  rw [hw'] at hx
  exact hw hx

set_option maxHeartbeats 800000 in
include hχ in
/-- A finite vector with nonzero projected restriction produces a nonzero
intertwiner from the finite factor by taking a tensor slice. -/
theorem AutomorphicTensorFactors.exists_nonzero_finiteUnitaryIntertwiner
    (w : D.ClozelFiniteScalarL2 hG ψ) (hwV : w.val ∈ V)
    (hwK : IsCanonicalL2FiniteVector hG K₀ w.val) (hw : P w ≠ 0) :
    ∃ f : Representation.IntertwiningMap (S.finiteAction.comp ιf)
      (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom), f ≠ 0 := by
  exact nonzero_finiteIntertwiningMap_of_tprod (S.finiteAction.comp ιf)
    (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom) _
    (S.projectedUnitaryMap_ne_zero hχ hU hD hpos hψ T₀ hT₀ w hwV hwK hw)

end Langlands.Shimura.CentralSimpleUnitaryData
