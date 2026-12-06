import Langlands.Shimura.PEL.HarrisNormOneConstituentDifferential
import Langlands.Shimura.Unitary.HarrisBallHaarSquareIntegrability
import Langlands.Shimura.Unitary.HarrisUnitaryReindex

/-! # The finite-vector differential in a reindexed constituent chart -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace

open Langlands.Algebra.RankOneMatrix

universe u v w h b

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 2)}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ}
  {P : RealRepresentation.{u,v,w,h} D C} (V : P.NormOneUnitarySubspace)
  {J : Type} [DecidableEq J] (e : (E →+* ℝ) ≃ J)

local notation "n" => (r + 2 : ℕ)
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "H" => HarrisUnitaryGroup n I d
local notation "H'" => HarrisUnitaryGroup n J (e d)
local notation "K" => harrisUnitaryCompact n I d
local notation "K'" => harrisUnitaryCompact n J (e d)
local notation "reindex" => harrisUnitaryReindex e d
local notation "reindexK" => harrisUnitaryCompactReindex e d
local notation "ι" => harrisNormOnePairInclusion D C

private local instance : Fintype I := Fintype.ofFinite I

/-- The chart action of a constituent transported through a reindexing of real places. -/
def reindexedChartAction : H' →* (V.carrier →L[ℂ] V.carrier) :=
  V.chartAction.comp (reindex).symm.toMonoidHom

local notation "U" => V.reindexedChartAction e

theorem continuous_reindexedChartAction : IsContinuousRepresentation U := by
  let g : H' × V.carrier → H × V.carrier := fun p => ((reindex).symm p.1, p.2)
  let f₀ : H × V.carrier → V.carrier := fun p => V.chartAction p.1 p.2
  have hg : Continuous g :=
    ((reindex).symm.continuous.comp continuous_fst).prodMk continuous_snd
  have h : Continuous f₀ := V.continuous_chartAction
  change Continuous (f₀ ∘ g)
  exact Continuous.comp h hg

theorem isTopologicallyIrreducible_reindexedChartAction
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.normOneUnitaryAction) V.carrier) :
    IsTopologicallyIrreducible U := by
  have h := V.isTopologicallyIrreducible_chartAction hV
  refine ⟨h.1, fun W hW hstable => h.2 W hW fun g x hx => ?_⟩
  have hp := hstable (reindex g) x hx
  change V.chartAction ((reindex).symm (reindex g)) x ∈ W at hp
  rwa [(reindex).symm_apply_apply] at hp

theorem reindexedChartAction_unitary (hP : P.IsUnitaryOnNormOne) (g : H') (x y : V.carrier) :
    ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  V.chartAction_unitary hP ((reindex).symm g) x y

theorem isFiniteVector_reindexedChartAction_iff (x : V.carrier) :
    IsFiniteVector (normCompactRepresentation K' U) x ↔
      IsFiniteVector (normCompactRepresentation K V.chartAction) x := by
  have hspan : orbitSpan (normCompactRepresentation K' U) x =
      orbitSpan (normCompactRepresentation K V.chartAction) x := by
    unfold orbitSpan
    congr 1
    exact (reindexK).symm.surjective.range_comp
      (fun k : K => normCompactRepresentation K V.chartAction k x)
  change Module.Finite ℂ (orbitSpan (normCompactRepresentation K' U) x) ↔
    Module.Finite ℂ (orbitSpan (normCompactRepresentation K V.chartAction) x)
  rw [hspan]

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (hP : P.IsUnitaryOnNormOne)
  {M : Type b} [AddCommGroup M] [Module ℂ M]

/-- Include the constituent's finite part in the Hilbert space of the chart. -/
def chartFiniteInclusion :
    ↥((V.finiteSubrepresentation hχ hP).toSubmodule) →ₗ[ℂ] ↥V.carrier := by
  let T := (V.finiteSubrepresentation hχ hP).toSubmodule
  change T →ₗ[ℂ] V.carrier
  exact
    { toFun := fun x : T => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem chartFiniteInclusion_injective : Function.Injective (chartFiniteInclusion V hχ hP) := by
  intro x y he
  have hv := congrArg (fun z : V.carrier => z.val) he
  exact Subtype.ext (Subtype.ext hv)

variable (f : M →ₗ[ℂ] (V.finiteSubrepresentation hχ hP).toSubmodule)

local notation "j" => LinearMap.comp (chartFiniteInclusion V hχ hP) f

theorem chartFiniteMap_isFiniteVector (x : M) :
    IsFiniteVector (normCompactRepresentation K' U) (j x) :=
  (V.isFiniteVector_reindexedChartAction_iff e _).mpr
    ((V.chartFiniteEquiv hχ hP (f x)).property)

theorem chartFiniteMap_reindexedCompact
    (ρ : Representation ℂ (D.archimedeanCentralizer C) M)
    (hf : ∀ k x, f (ρ k x) = (V.finiteSubrepresentation hχ hP).toRepresentation k (f x))
    (k : K') (x : M) :
    j (ρ ((ι).groupHom ((reindexK).symm k)) x) = U k.val (j x) := by
  change (V.chartFiniteEquiv hχ hP (f (ρ ((ι).groupHom ((reindexK).symm k)) x))).val =
    V.chartAction ((reindex).symm k.val) (j x)
  rw [hf, V.chartFiniteEquiv_intertwines hχ hP]
  rfl

variable [Fintype J] in
theorem differentiates_reindexedChartAction_of_finiteLie
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hf : ∀ X x, f (π X x) = V.finiteLie hχ hP X (f x)) :
    HarrisUnitaryDifferentiates U j
      ((π.comp (D.complexLieChartEquiv C).symm.toLieHom).comp
        (harrisLieReindex e n).symm.toLieHom) := by
  intro Y x
  let Y₀ : {X : I → Mat // harrisArchimedeanInvolution n I d X = -X} :=
    ⟨(harrisMatrixReindex e n).symm (Y : J → Mat),
      harrisMatrixReindex_symm_skew e d _
        (mem_harrisUnitaryLieModel_iff.mp Y.property)⟩
  have hexp (s : ℝ) :
      (reindex).symm (harrisUnitaryExp n J (e d) (s • Y)) = chartExp Y₀ s := by
    apply Subtype.ext
    apply Units.ext
    rw [harrisUnitaryReindex_symm_exp_matrix, chartExp_matrix]
    congr 1
  have h := V.chartAction_hasDerivAt hχ hP Y₀ (f x)
  convert h using 1
  · funext s
    change V.chartAction ((reindex).symm (harrisUnitaryExp n J (e d) (s • Y))) (j x) =
      V.chartAction (chartExp Y₀ s) (j x)
    rw [hexp]
  · change (V.chartFiniteEquiv hχ hP (f (π ((ι).lieHom
      (HarrisUnitaryLieAlgebra.mk (Y₀ : I → Mat))) x))).val =
      (V.chartFiniteEquiv hχ hP (V.finiteLie hχ hP ((ι).lieHom
        (HarrisUnitaryLieAlgebra.mk (Y₀ : I → Mat))) (f x))).val
    rw [hf]

private local instance : MeasurableSpace H := borel H
private local instance : BorelSpace H := ⟨rfl⟩
private local instance : MeasurableSpace H' := borel H'
private local instance : BorelSpace H' := ⟨rfl⟩

theorem memLp_reindexedChartAction_iff (ν : Measure H) (p : ℝ≥0∞) (x y : V.carrier) :
    MemLp (fun g : H' => ⟪x, U g y⟫_ℂ) p (Measure.map reindex ν) ↔
      MemLp (fun g : H => ⟪x, V.chartAction g y⟫_ℂ) p ν := by
  let F' : H' → ℂ := fun g => ⟪x, U g y⟫_ℂ
  have hfun : F' ∘ (reindex).toHomeomorph = fun g : H => ⟪x, V.chartAction g y⟫_ℂ := by
    funext g
    change ⟪x, V.chartAction ((reindex).symm (reindex g)) y⟫_ℂ = _
    rw [(reindex).symm_apply_apply]
  rw [← hfun]
  exact (reindex).toHomeomorph.isClosedEmbedding.measurableEmbedding.memLp_map_measure_iff

end Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace
