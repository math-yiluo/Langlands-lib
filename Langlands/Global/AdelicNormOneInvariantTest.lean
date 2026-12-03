import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicEisensteinModulusLine
import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction

/-! # Removing the unitary split-centre character of a logarithmically weighted test -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Z₀" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Q" => RationalQuotient F G
local notation "S" => FinitePlotSmoothRationalFunctions F G

/-- Every logarithmically square-integrable test agrees on the norm-one group with
a split-centre-invariant test of the same kind. -/
def NormOneInvariantTestStatement : Prop :=
  ∀ (K : Subgroup A) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ Φ : A → ℂ, IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
      ∃ g : S,
        IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc (evaluate F G g.val) ∧
        IsLeftInvariantUnder F G Z₀ (evaluate F G g.val) ∧
        Set.EqOn (evaluate F G g.val) Φ (normOneSubgroup F G : Set A)

set_option maxHeartbeats 1500000 in
theorem normOneInvariantTest : NormOneInvariantTestStatement (F := F) (G := G) := by
  intro K N d rho hsmooth hcalc hK hrho Φ hΦ
  obtain ⟨hAut, ⟨nu, hCov⟩, ⟨m, hm⟩⟩ := hΦ
  let psi (x : A) := Φ x * parameterPower F G (imaginaryParameter F G (-nu)) x
  have hψ := ambientImaginaryTwistAutomorphic rho hsmooth hcalc hK hrho (-nu) hAut
  have hInv : IsLeftInvariantUnder F G Z₀ psi := by
    intro z hz x
    change Φ (z * x) * parameterPower F G (imaginaryParameter F G (-nu)) (z * x) = _
    rw [hCov z hz x, parameterPower_mul]
    have hCancel :
        parameterPower F G (imaginaryParameter F G nu) z *
          parameterPower F G (imaginaryParameter F G (-nu)) z = 1 := by
      rw [← parameterPower_add, ← map_add, add_neg_cancel, map_zero, parameterPower_zero]
    calc
      _ = (parameterPower F G (imaginaryParameter F G nu) z *
          parameterPower F G (imaginaryParameter F G (-nu)) z) * psi x := by unfold psi; ring
      _ = _ := by rw [hCancel, one_mul]
  let g := ofRationalSmoothFunction F G psi hψ.1 hψ.2.1
  have hEval : evaluate F G g.val = psi := rfl
  refine ⟨g, ?_, hEval.symm ▸ hInv, ?_⟩
  · rw [hEval]
    refine ⟨hψ, ⟨0, fun z hz x => ?_⟩, m, ?_⟩
    · rw [hInv z hz x, map_zero, parameterPower_zero, one_mul]
    have hψmeas : Measurable (fun y : Q => psi y.out) := by
      have hcomp : (fun y : Q => psi y.out) ∘ (LeftCosetSpace.mk (rationalSubgroup F G)) = psi := by
        funext x
        obtain ⟨q, hq, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) x
        change psi (LeftCosetSpace.mk (rationalSubgroup F G) x).out = psi x
        rw [hout]
        exact hψ.1 q hq x
      have hmeas : Measurable ((fun y : Q => psi y.out) ∘ (LeftCosetSpace.mk (rationalSubgroup F G))) := by
        rw [hcomp]
        exact hψ.2.1.1.measurable
      exact measurable_from_quotient.mpr hmeas
    have hweight := (Complex.measurable_ofReal.comp (measurable_rationalLogHeight rho)).pow_const m
    refine hm.congr_norm (hψmeas.div hweight).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    simp only [psi, norm_div, norm_mul, ConstantTermDecay.norm_parameterPower_imaginaryParameter, mul_one]
  · intro x hx
    rw [hEval]
    change Φ x * parameterPower F G (imaginaryParameter F G (-nu)) x = Φ x
    rw [parameterPower_of_characterLog_eq_zero _ ((characterLog_eq_zero_iff F G _).mpr hx), mul_one]

end Langlands.Global
