import Langlands.Representation.Archimedean.RealPrincipalSeriesClosedImageAt
import Langlands.Representation.Archimedean.RealPrincipalSeriesReverseWordBound
import Langlands.Representation.Archimedean.RealPrincipalSeriesWordFromDirac
import Langlands.Representation.Archimedean.SmoothDerivativeOpenMapping

/-! # The real Casselman–Wallach bound from a closed principal-series image -/

noncomputable section

open Langlands.LocalFactor.Archimedean Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

universe uV uE₁ uE₂

local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "S" cs:max => List.map RealBlock.character cs
local notation "V₀" n:max cs:max =>
  kFiniteFunctions (realStandardModule n (S cs)) (unitaryCompact ℝ n)
local notation "P" rank:max cs:max => RealStandardCompactBanach.representation (n := rank) (S cs)
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation "j" rank:max cs:max => compactFiniteEquiv (n := rank) (S cs)

/-- The genuine word-seminorm comparison for the single group `GL_(r+1)(ℝ)`. -/
def RealSmoothCasselmanWallachBoundAt (r : ℕ) : Prop :=
  ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin (r + 1)) ℝ) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (E₁ : Type uE₁) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    (R₁ : Langlands.GeneralLinear (r + 1) ℝ →* (E₁ →L[ℂ] E₁))
    (E₂ : Type uE₂) [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    (R₂ : Langlands.GeneralLinear (r + 1) ℝ →* (E₂ →L[ℂ] E₂))
    (e : V ≃ₗ[ℂ] smoothKFinite ℝ (r + 1) R₁)
    (f : V →ₗ[ℂ] DerivativeSmoothVectors (matrixModel ℝ (r + 1)) R₂),
    IsIrreducibleGKModule ρ π → IsAdmissibleGKModule ρ →
    IsContinuousRepresentation R₁ → IsContinuousRepresentation R₂ →
    IsSmoothGKIntertwiner ℝ (r + 1) R₁ ρ π
      ((smoothKFinite ℝ (r + 1) R₁).subtype.comp e.toLinearMap) →
    IsSmoothGKIntertwiner ℝ (r + 1) R₂ ρ π f →
      ∃ (W : Finset (List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ))) (C : ℝ),
        ∀ v : V,
          ‖DerivativeSmoothVectors.derivativeCLM (matrixModel ℝ (r + 1)) R₂ [] (f v)‖ ≤
            C * ∑ Xs ∈ W,
              ‖DerivativeSmoothVectors.derivativeCLM (matrixModel ℝ (r + 1)) R₁ Xs
                (e v : DerivativeSmoothVectors (matrixModel ℝ (r + 1)) R₁)‖

set_option maxHeartbeats 1500000 in
/-- A smooth extension of the scalar quotient in a closed scalar presentation
is surjective onto any actual Banach smooth realization of its algebraic quotient. -/
theorem realSmoothScalarQuotient_surjective_of_closedImageFor
    (hDirac : RealStandardCompactDirac.RealStandardCompactDiracStatement)
    (r : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (K (r + 1)) V} {π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (E₁ : Type uE₁) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    (R₁ : Langlands.GeneralLinear (r + 1) ℝ →* (E₁ →L[ℂ] E₁))
    (hGK : IsRealGKModule (r + 1) ρ π) (hadm : IsAdmissibleGKModule ρ) (hR₁ : IsContinuousRepresentation R₁)
    (e : V ≃ₗ[ℂ] smoothKFinite ℝ (r + 1) R₁)
    (he : IsSmoothGKIntertwiner ℝ (r + 1) R₁ ρ π ((smoothKFinite ℝ (r + 1) R₁).subtype.comp e.toLinearMap))
    {cs es : List RealCharacterData} (hes : es.length = r + 1)
    (q : V₀ (r + 1) cs →ₗ[ℂ] V) (B : V →ₗ[ℂ] V₀ (r + 1) es)
    (hqSurj : Function.Surjective q) (hBInj : Function.Injective B)
    (hB : IsRealStandardEmbedding (r + 1) ρ π (S es) B)
    (T : D (r + 1) (P (r + 1) cs) →L[ℂ] D (r + 1) (P (r + 1) es))
    (hTClosed : IsClosed (Set.range T))
    (hT : ∀ w, T (((j (r + 1) cs) w).val) = ((j (r + 1) es) (B (q w))).val)
    (Q : D (r + 1) (P (r + 1) cs) →L[ℂ] D (r + 1) R₁)
    (hQ : ∀ w, Q (((j (r + 1) cs) w).val) = (e (q w)).val) :
    Function.Surjective Q ∧ ∀ x ∈ smoothKFinite ℝ (r + 1) R₁,
      ∃ y ∈ smoothKFinite ℝ (r + 1) (P (r + 1) cs), Q y = x := by
  let n := r + 1
  obtain ⟨_, J, hJG, hJ, hJin⟩ := realPrincipalSeriesReverseWordBound hDirac
    (realPrincipalSeriesWordBound_of_compactDirac.{uE₁} hDirac) r es hes V ρ π E₁ R₁ e B hGK hadm hR₁ he hB
  let F := smoothKFinite ℝ n (P n cs)
  let ι : F → D n (P n cs) := Subtype.val
  have hι : DenseRange ι := by
    change Dense (Set.range (Subtype.val : F → D n (P n cs)))
    rw [Subtype.range_coe]
    exact realSmoothCompactFiniteDensity n _ (P n cs)
      (RealStandardCompactBanach.isContinuousRepresentation (S cs))
  have hcomp : (T : D n (P n cs) → D n (P n es)) = J ∘ Q := by
    apply hι.equalizer T.continuous (J.continuous.comp Q.continuous)
    funext x
    obtain ⟨w, rfl⟩ := (j n cs).surjective x
    change T (((j n cs) w).val) = J (Q (((j n cs) w).val))
    rw [hT, hQ]
    exact (hJ (q w)).symm
  have hQf (x : D n R₁) (hx : x ∈ smoothKFinite ℝ n R₁) :
      ∃ y ∈ F, Q y = x := by
    obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨w, hw⟩ := hqSurj v
    refine ⟨((j n cs) w).val, ((j n cs) w).prop, ?_⟩
    rw [hQ]
    exact congrArg Subtype.val ((congrArg e hw).trans hv)
  have hQDense : DenseRange Q := by
    show Dense (Set.range Q)
    apply (realSmoothCompactFiniteDensity n E₁ R₁ hR₁).mono
    intro x hx
    obtain ⟨y, _, hy⟩ := hQf x hx
    exact ⟨y, hy⟩
  have hQSurj := realSmoothSurjectivityComparison n E₁ (Carrier n (S es)) R₁ (P n es) J hR₁
    (fun k => hJG (Unitary.toUnits k)) ((hJin hBInj).comp Subtype.val_injective) _ Q hQDense (hcomp ▸ hTClosed)
  exact ⟨hQSurj, hQf⟩

set_option maxHeartbeats 2100000 in
/-- Closed image can be checked in concrete scalar models. The reverse word estimate
extends the embedding out of the arbitrary source Banach realization, so the closed
composite image forces surjectivity of its principal-series quotient. -/
theorem realSmoothCasselmanWallachBoundAt_of_compactDirac_closedImageAt
    (hDirac : RealStandardCompactDirac.RealStandardCompactDiracStatement)
    (r : ℕ) (hClosed : RealPrincipalSeriesClosedImageAt.{uV} r) :
    RealSmoothCasselmanWallachBoundAt.{uV, uE₁, uE₂} r := by
  intro V _ _ ρ π E₁ _ _ _ R₁ E₂ _ _ _ R₂ e f hirr hadm hR₁ hR₂ he hf
  let n := r + 1
  have hGK := isRealGKModule_of_smoothKFiniteEquiv hR₁ e he
  obtain ⟨cs, es, q, B, hcs, hes, hqSurj, hBInj, hq, hB, T, hTClosed, hT⟩ :=
    hClosed V ρ π hGK hirr hadm
  let a := (smoothKFinite ℝ n R₁).subtype.comp e.toLinearMap
  have hqa : IsSmoothGKIntertwiner ℝ n R₁ (realStandardRep n (S cs))
      (realStandardLie n (S cs)) (a.comp q) := by
    constructor
    · intro k w
      change a (q (realStandardRep n (S cs) k w)) = _
      rw [hq.map_realStandardRep]
      exact he.1 k (q w)
    · intro X w
      change a (q (realStandardLie n (S cs) (1 ⊗ₜ[ℝ] X) w)) = _
      rw [hq.map_realStandardLie]
      exact he.2 X (q w)
  obtain ⟨Q, ⟨hQG, hQ⟩, _⟩ := realPrincipalSeriesSmoothExtension_of_wordBound
    (realPrincipalSeriesWordBound_of_compactDirac.{uE₁} hDirac) r cs hcs R₁ hR₁ (a.comp q) hqa
  obtain ⟨hQSurj, hQf⟩ := realSmoothScalarQuotient_surjective_of_closedImageFor
    hDirac r E₁ R₁ hGK hadm hR₁ e he hes q B hqSurj hBInj hB T hTClosed hT Q hQ
  let F := smoothKFinite ℝ n (P n cs)
  have hOp := isOpenMap_of_surjective_units
    (RealStandardCompactBanach.isContinuousRepresentation (S cs)) hR₁ Q hQSurj
  have hqf : IsSmoothGKIntertwiner ℝ n R₂ (realStandardRep n (S cs))
      (realStandardLie n (S cs)) (f.comp q) := by
    constructor
    · intro k w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hq.map_realStandardRep, hf.1]
    · intro X w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hq.map_realStandardLie, hf.2]
  obtain ⟨W, C, hC, hBound⟩ := realPrincipalSeriesWordBound_of_compactDirac.{uE₂}
    hDirac r cs hcs E₂ R₂ (f.comp q) hR₂ hqf
  obtain ⟨U, A, _, hLift⟩ := realSmoothQuotientWordLift (P n cs) R₁ Q
    (RealStandardCompactBanach.isContinuousRepresentation (S cs)) hOp
    (fun k => hQG (Unitary.toUnits k)) hQf W
  refine ⟨U, C * A, fun v => ?_⟩
  obtain ⟨x, hx, hxQ, hxBound⟩ := hLift (e v).val (e v).prop
  obtain ⟨w, hw⟩ := (j n cs).surjective (⟨x, hx⟩ : F)
  have hwe : ((j n cs) w).val = x := congrArg Subtype.val hw
  have hwv : q w = v := e.injective (Subtype.ext (by
    change (a.comp q) w = (e v).val
    rw [← hQ w, hwe, hxQ]))
  have h := hBound w
  change ‖derivativeCLM (I n) R₂ [] (f (q w))‖ ≤
    C * ∑ Xs ∈ W, ‖derivativeCLM (I n) (P n cs) Xs ((j n cs) w).val‖ at h
  rw [hwv, hwe] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hxBound hC).trans_eq (by rw [mul_assoc]))

/-- Compact Dirac approximation and closed scalar images imply the whole word bound. -/
def RealSmoothCasselmanWallachClosedImageReductionStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement →
  RealPrincipalSeriesClosedImageStatement.{uV} →
    RealSmoothCasselmanWallachBoundStatement.{uV, uE₁, uE₂}

theorem realSmoothCasselmanWallachBound_of_compactDirac_closedImage :
    RealSmoothCasselmanWallachClosedImageReductionStatement.{uV, uE₁, uE₂} :=
  fun hDirac hClosed r => realSmoothCasselmanWallachBoundAt_of_compactDirac_closedImageAt hDirac r (hClosed r)

end Langlands.Archimedean
