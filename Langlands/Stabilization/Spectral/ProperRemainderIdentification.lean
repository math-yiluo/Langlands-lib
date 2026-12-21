import Langlands.Stabilization.Spectral.ProperRemainder

/-! # The independent sum of the selected proper contributions -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
  Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
  Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe u w

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ) (h : ProperInputs.{w})
  (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

local notation "H" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure (AdelicGroupPoints F G))

/-- A transfer family realizes the specified function formula on the continuous sections. -/
def Realizes (T : ∀ i : R.Pair, (R.P i.1).Space ≃ₗᵢ[ℂ] (R.Q i).Space) : Prop :=
  ∀ i : R.Pair, RealizesTransfer B.θ B.ω (R.groupP i.1) (R.trivial i.1) i.2.rep B.a
    (R.source h i.1).R (R.target h i).R (T i)

/-- The return maps agree with the continued global standard operators at zero. -/
def Standard (J : ∀ i : R.Pair, (R.Q i).Space →L[ℂ] (R.P i.1).Space) : Prop :=
  ∀ i, (R.Q i).IsStandardAtZero (R.P i.1) (J i)

/-- The normalized contribution for one pair. First transfer the section, then apply
the standard return map and the integrated action, and compress to the selected span. -/
def contribution {f : H → ℂ} (hf : Integrable f μ) (p : A) (i : R.Pair)
    (T : (R.P i.1).Space ≃ₗᵢ[ℂ] (R.Q i).Space)
    (J : (R.Q i).Space →L[ℂ] (R.P i.1).Space) : ℂ :=
  let S := R.source h i.1
  let ρ := characterTwist S.ρ B.ξ
  let hρ := norm_characterTwist S.right.norm B.ξ
  let E := selectedSpan (s.parts L V ρ hρ)
  let U := testOperator μ ρ hρ (S.measurable μ) (B.test f p) (B.integrable_test hf p)
  (mwWeight (R.P i.1) B.θ i.2.rep : ℂ) * operatorTrace (summandCompression E
    (U ∘L (J ∘L T.toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The MW sum over rational conjugacy classes and then regular twisted classes. -/
def mwSum [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    {f : H → ℂ} (hf : Integrable f μ) (p : A)
    (T : ∀ i : R.Pair, (R.P i.1).Space ≃ₗᵢ[ℂ] (R.Q i).Space)
    (J : ∀ i : R.Pair, (R.Q i).Space →L[ℂ] (R.P i.1).Space) : ℂ :=
  ∑ l : κ, ∑ q : RegularClass (R.levi l),
    R.contribution h s L V hf p ⟨l, q⟩ (T ⟨l, q⟩) (J ⟨l, q⟩)

end ProperFamily

/-- The constructed operators meet both defining conditions and give the same remainder
as every realization of the indicated transfer and standard return maps. -/
def ProperRemainderIdentificationStatement : Prop :=
  ProperCoefficientStatement → StandardAtZeroStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    (s : Label F G D.hsmooth)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F))
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar) (p : A),
    let P := R.terms h s L V
    (∀ i : R.Pair, LeviHeight.IsMWRegular (R.P i.1) B.θ i.2.rep) ∧
    R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∀ T J, R.Realizes h T → R.Standard J →
      P.remainder (B.test f) (B.integrable_test hf) p = R.mwSum h s L V hf p T J

end Langlands.Stabilization.Spectral
