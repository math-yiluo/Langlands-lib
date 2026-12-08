import Langlands.Shimura.PEL.HarrisKottwitzMultiplicitySupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The real intertwiner line of a Harris column -/

noncomputable section

open NumberField

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Archimedean Langlands.Global
  Langlands.GroupScheme Langlands.Shimura.LevelHecke Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  {K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints}
  {i : S.Index} (column : S.LevelColumn χ K i) {c : ℂ}
  (hc : ∀ t : ℝ,
    (χ⁻¹ (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ) =
      Complex.exp (c * t))

include hc in
private theorem levelColumn_exponent_eq : column.exponent = c := by
  have hd (b : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * b)) b 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const b).cexp
  have h : (fun t : ℝ => Complex.exp ((t : ℂ) * column.exponent)) =
      fun t : ℝ => Complex.exp ((t : ℂ) * c) := by
    funext t
    simpa only [mul_comm] using (column.character_exp t).symm.trans (hc t)
  have hcolumn := hd column.exponent
  rw [h] at hcolumn
  exact hcolumn.unique (hd c)

include hc in
private theorem levelColumn_finiteEquiv_comp (a : D.archimedeanCentralizer C ⊕ D.complexLieAlgebra) :
    column.finiteEquiv.toLinearMap ∘ₗ S.inverseScaleGkOperators χ c i a =
      column.real.gkOperators a ∘ₗ column.finiteEquiv.toLinearMap := by
  rcases a with k | X <;> refine LinearMap.ext fun u => ?_
  · change column.finiteEquiv
      ((inversePositiveScaleCharacter D.rationalInvolution χ (harrisCompactScalar D C k) : ℂ) •
        (S.tensor i).compactAction k u) = column.real.compactAction k (column.finiteEquiv u)
    rw [inversePositiveScaleCharacter_apply]
    exact column.compact_eq k u
  · change column.finiteEquiv ((S.tensor i).lieAction X u +
      D.adelicScaleLieCharacter C c X • u) = column.real.lie X (column.finiteEquiv u)
    rw [← S.levelColumn_exponent_eq column hc]
    exact column.lie_eq X u

include hc in
/-- On an eligible real column the inverse-scale archimedean tensor factor has
the same intertwiner line as the realized Harish-Chandra module. -/
theorem exists_columnGkIntertwiner_line (Q : RealRepresentation.{0, 0, 0, 0} D C)
    (hQ : IsIrreducibleGKModule Q.compactAction Q.lie)
    (hcolumn : IsIrreducibleGKModule column.real.compactAction column.real.lie) :
    ∃ φ : Q.finitePart.toSubmodule →ₗ[ℂ] (S.tensor i).archimedean,
      (∀ a, φ ∘ₗ Q.gkOperators a = S.inverseScaleGkOperators χ c i a ∘ₗ φ) ∧
      (φ ≠ 0 ↔ Q.IsInfinitesimallyEquivalent column.real) ∧
      ∀ f : Q.finitePart.toSubmodule →ₗ[ℂ] (S.tensor i).archimedean,
        (∀ a, f ∘ₗ Q.gkOperators a = S.inverseScaleGkOperators χ c i a ∘ₗ f) →
        ∃ b : ℂ, f = b • φ := by
  obtain ⟨ψ, hψ, hne, hspan⟩ := Q.exists_gkIntertwiner_line column.real hQ hcolumn
  let e := column.finiteEquiv
  let B := S.inverseScaleGkOperators χ c i
  have he (a) (u : (S.tensor i).archimedean) :
      e (B a u) = column.real.gkOperators a (e u) :=
    LinearMap.congr_fun (S.levelColumn_finiteEquiv_comp column hc a) u
  let φ := e.symm.toLinearMap ∘ₗ ψ
  have hφ (x : Q.finitePart.toSubmodule) : e (φ x) = ψ x := e.apply_symm_apply _
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro a
    refine LinearMap.ext fun x => e.injective ?_
    change e (φ (Q.gkOperators a x)) = e (B a (φ x))
    calc
      _ = ψ (Q.gkOperators a x) := hφ _
      _ = column.real.gkOperators a (ψ x) := LinearMap.congr_fun (hψ a) x
      _ = column.real.gkOperators a (e (φ x)) :=
        congrArg (column.real.gkOperators a) (hφ x).symm
      _ = _ := (he a (φ x)).symm
  · rw [← hne, ne_eq, ne_eq]
    apply not_congr
    constructor
    · intro hz
      refine LinearMap.ext fun x => (hφ x).symm.trans ?_
      simp only [hz, LinearMap.zero_apply, map_zero]
    · intro hz
      refine LinearMap.ext fun x => e.injective ?_
      change e (φ x) = e 0
      rw [hφ, hz, LinearMap.zero_apply, map_zero]
  · intro f hf
    have hf' (a) : (e.toLinearMap ∘ₗ f) ∘ₗ Q.gkOperators a =
        column.real.gkOperators a ∘ₗ (e.toLinearMap ∘ₗ f) := by
      refine LinearMap.ext fun x => ?_
      change e (f (Q.gkOperators a x)) = column.real.gkOperators a (e (f x))
      exact (congrArg e (LinearMap.congr_fun (hf a) x)).trans (he a (f x))
    obtain ⟨b, hb⟩ := hspan (e.toLinearMap ∘ₗ f) hf'
    refine ⟨b, LinearMap.ext fun x => e.injective ?_⟩
    change e (f x) = e (b • φ x)
    rw [map_smul, hφ]
    exact LinearMap.congr_fun hb x

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
