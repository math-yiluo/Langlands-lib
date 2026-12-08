import Langlands.Representation.Archimedean.UnitaryIndexTwoSplitting
import Langlands.Shimura.PEL.HarrisNormOneConstituentCoefficients
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneOrthogonal
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneSmoothImages

/-! # The matrix restriction of a full real constituent -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set
open Langlands.Analysis Langlands.Archimedean Langlands.QuotientIntegration
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "Gᵤ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (β : normOne D.rationalInvolution →* (X →L[ℂ] X))

/-- Restrict the full real norm-one action to the matrix unitary group. -/
def multiplierOneMatrixAction : Gᵤ →* (X →L[ℂ] X) :=
  (β.comp (U).toSubgroup.subtype).comp (e).symm.toMonoidHom

local notation "βU" => β.comp (OpenSubgroup.toSubgroup (normOneMultiplierOne σ)).subtype
local notation "γ" => multiplierOneMatrixAction D C β

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  [CompleteSpace X]
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

local notation "α" => quotientRealAction D.rationalInvolution μH ν hν
local notation "V" => Lp ℂ 2 ν

set_option maxHeartbeats 1000000 in
/-- The matrix restriction of an irreducible real level-fixed constituent
has the differentiated compact-finite action and has smooth images in
compact quotient models. -/
theorem multiplierOneMatrixAction_properties
    (hJ : IsCompact (J : Set Gf))
    (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
    (hIrr : IsTopologicallyIrreducible β)
    (S : X →ₗᵢ[ℂ] V) (hS : ∀ g x, S (β g x) = α g (S x))
    (hSJ : ∀ x : X, S x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    HasMultiplierOneDifferential D C γ ∧ HasMultiplierOneSmoothImages D C γ := by
  have hg (a : (U).toSubgroup) : γ (e a) = β a :=
    congrArg (fun b : (U).toSubgroup => β b) ((e).symm_apply_apply a)
  have hx (g : Gᵤ) (x y : X) : inner ℂ (γ g x) (γ g y) = inner ℂ x y :=
    hβ ((e).symm g) x y
  have hres : IsTopologicallyIrreducible βU ∨
      Nonempty (UnitaryIndexTwoSplitting β (U).toSubgroup) := by
    rcases normOneUnitary_eq_top_or_index_eq_two σ with ht | htwo
    · refine Or.inl ⟨hIrr.1, fun P hc hs => hIrr.2 P hc ?_⟩
      intro g x hx
      have hg : g ∈ (U).toSubgroup := show g ∈ normOneUnitary σ from ht.symm ▸ Subgroup.mem_top g
      exact hs ⟨g, hg⟩ x hx
    · exact irreducible_or_unitaryIndexTwoSplitting β (U).toSubgroup htwo hβ hIrr
  rcases hres with h | hs
  · have hirr : IsTopologicallyIrreducible γ := by
      refine ⟨h.1, fun P hc hs => h.2 P hc ?_⟩
      intro a x hx
      change β a x ∈ P
      simpa only [hg] using hs (e a) x hx
    have hS' (a : (U).toSubgroup) (x : X) :
        S (γ (e a) x) = quotientMultiplierOneAction σ μH ν hν a (S x) :=
      (congrArg (fun T => S (T x)) (hg a)).trans (hS a x)
    exact ⟨hasMultiplierOneDifferential_of_levelFixed D C μH ν hν J γ hJ hx hirr S hS' hSJ,
      hasMultiplierOneSmoothImages_of_levelFixed D C γ μH ν hν J hJ hx hirr S hS' hSJ⟩
  · obtain ⟨s⟩ := hs
    let W := s.summand
    let : CompleteSpace W := s.irreducible_summand.1.completeSpace_coe
    let : CompleteSpace Wᗮ := s.irreducible_orthogonal.1.completeSpace_coe
    let ρ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp βU
    have hs (P : Submodule ℂ X) [CompleteSpace P] (hP : IsIrreducibleSubrepresentation ρ P) :
        HasMultiplierOneDifferential D C
          (restrictAction γ P (fun g z hz => hP.2.2.1 ((e).symm g) z hz)) ∧
        HasMultiplierOneSmoothImages D C
          (restrictAction γ P (fun g z hz => hP.2.2.1 ((e).symm g) z hz)) := by
      let γP := restrictAction γ P (fun g z hz => hP.2.2.1 ((e).symm g) z hz)
      have hirrP := isTopologicallyIrreducible_invariantSubmodule β (U).toSubgroup P hP
      have hirr : IsTopologicallyIrreducible γP := by
        refine ⟨hirrP.1, fun T hc hs => hirrP.2 T hc ?_⟩
        intro a z hz
        have he : γP (e a) z =
            invariantSubmoduleRepresentation βU P (fun a z => hP.2.2.1 a z z.prop) a z :=
          Subtype.ext (congrArg (fun F : X →L[ℂ] X => F z) (hg a))
        exact he ▸ hs (e a) z hz
      let SP := S.comp P.subtypeₗᵢ
      have hSP (a : (U).toSubgroup) (z : P) :
          SP (γP (e a) z) = quotientMultiplierOneAction σ μH ν hν a (SP z) :=
        (congrArg (fun F => S (F z)) (hg a)).trans (hS a z)
      have hPi (g : Gᵤ) (x y : P) : inner ℂ (γP g x) (γP g y) = inner ℂ x y := hx g x y
      exact ⟨hasMultiplierOneDifferential_of_levelFixed D C μH ν hν J γP hJ hPi hirr SP
          hSP (fun z => hSJ z),
        hasMultiplierOneSmoothImages_of_levelFixed D C γP μH ν hν J hJ hPi hirr SP
          hSP (fun z => hSJ z)⟩
    let hW (g : Gᵤ) (z : X) (hz : z ∈ W) := s.irreducible_summand.2.2.1 ((e).symm g) z hz
    let hWo (g : Gᵤ) (z : X) (hz : z ∈ Wᗮ) := s.irreducible_orthogonal.2.2.1 ((e).symm g) z hz
    have hw := hs W s.irreducible_summand
    have hwo := hs Wᗮ s.irreducible_orthogonal
    exact ⟨hasMultiplierOneDifferential_of_orthogonal D C γ W hW hWo hw.1 hwo.1,
      hasMultiplierOneSmoothImages_of_orthogonal D C γ W hW hWo hw.2 hwo.2⟩

/-- In particular, the differentiated compact-finite action exists on
the restriction of a full irreducible real constituent at finite level. -/
theorem hasMultiplierOneDifferential_of_irreducible_normOne
    (hJ : IsCompact (J : Set Gf))
    (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
    (hIrr : IsTopologicallyIrreducible β)
    (S : X →ₗᵢ[ℂ] V) (hS : ∀ g x, S (β g x) = α g (S x))
    (hSJ : ∀ x : X, S x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    HasMultiplierOneDifferential D C γ :=
  (multiplierOneMatrixAction_properties D C β μH ν hν J hJ hβ hIrr S hS hSJ).1

end Langlands.Shimura.KottwitzGlobal
