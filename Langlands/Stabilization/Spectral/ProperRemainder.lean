import Langlands.Stabilization.Spectral.LeviHeightAction
import Langlands.Stabilization.Spectral.ProperCoefficient
import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTerms

/-! # The proper Levi family and the selected induced operators -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "μ" => (Measure.haar : Measure (AdelicGroupPoints F G))

/-- One rational conjugacy class of proper Levi images at each index. The parabolics
and their transports are geometric input. There are no representation or trace fields. -/
structure ProperFamily (D : InductionData F G) (B : Datum D.hG A) (κ : Type w) where
  geometric : LeviHeight.IsGeometricTwist B.θ
  continuous : Continuous B.ω
  rational : ∀ x ∈ Γ, B.ω x = 1
  M : κ → GroupScheme (Spec (CommRingCat.of F))
  [affine : ∀ l, IsAffine (M l).X.left]
  [finiteType : ∀ l, LocallyOfFiniteType (M l).X.hom]
  P : ∀ l, InducingParabolic D (M l)
  proper : ∀ l, (leviDatum (P l) B.θ).MF ≠ Γ
  covers : ∀ {P₀ M₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P₀.X.left] [IsAffine M₀.X.left] [LocallyOfFiniteType M₀.X.hom]
    (p : P₀ ⟶ G) (m : M₀ ⟶ P₀), IsParabolicSubgroup p → IsRationalLeviSubgroup m →
    parabolicLeviRationalImage F p m ≠ Γ →
    ∃! l, ∃ g ∈ Γ, (parabolicLeviRationalImage F p m).map (MulAut.conj g).toMonoidHom =
      (leviDatum (P l) B.θ).MF
  Q : ∀ i : Σ l, RegularClass (leviDatum (P l) B.θ), InducingParabolic D (M i.1)
  transport : ∀ i, (P i.1).Transport (Q i) (adjoint B.θ i.2.rep)
  conjugate : ∀ i, parabolicUnipotentImage F (Q i).p (Q i).iU =
    (leviDatum (P i.1) B.θ).UP.map (adjoint B.θ i.2.rep).toMonoidHom
  normOne : ∀ l, (leviDatum (P l) B.θ).MF ⊔ (leviDatum (P l) B.θ).UP ≤ normOneSubgroup F G
  trivial : ∀ l, ∀ x ∈ (leviDatum (P l) B.θ).MF ⊔ (leviDatum (P l) B.θ).UP, B.ω x = 1

/-- The geometric and analytic results used in constructing the operators. -/
structure ProperInputs : Prop where
  heights : LeviHeightActionStatement
  sections : InducedRealizationStatement
  transfer : InducedTransferStatement
  standard : StandardTermsStatement.{w}

namespace ProperFamily

attribute [instance] affine finiteType

variable {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ)

/-- The rational data and height coordinates of the chosen parabolic. -/
abbrev levi (l : κ) := leviDatum (R.P l) B.θ

/-- Proper pairs `(M,u)` indexed by the regular twisted normalizer classes. -/
abbrev Pair := Σ l, RegularClass (R.levi l)

/-- The left invariance subgroup at the source. -/
abbrev groupP (l : κ) := (R.levi l).MF ⊔ (R.levi l).UP

/-- The left invariance subgroup at `u.P`. -/
abbrev groupQ (i : R.Pair) := (R.groupP i.1).map (adjoint B.θ i.2.rep).toMonoidHom

theorem groupP_eq (l : κ) : R.groupP l =
    parabolicQuotientSubgroup F (R.P l).p (R.P l).iU (R.P l).l := sup_comm _ _

variable (h : ProperInputs.{w})

/-- The section realization on the source can be chosen once for all `u`, even
when the Levi has no regular class. -/
def source (l : κ) : (R.P l).RealizedAction B.ξ (R.groupP l) := by
  let t := h.sections F G (R.P l)
  let ρ := t.2.1.choose
  have hρ := t.2.1.choose_spec
  have e := t.2.2 hρ B.ξ B.continuous_ξ (R.groupP l) (R.groupP_eq l)
    (fun x hx => B.normOne x (R.normOne l hx))
  exact ⟨ρ, hρ, e.1.choose, e.1.choose_spec, e.2.choose_spec.2⟩

/-- The central relation used for the transfer is independent of the representative. -/
theorem transform (d : H) (z : H) (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) :
    B.ξ (adjoint B.θ d z) = B.ξ z * B.ω z := by
  rw [adjoint_apply, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  exact B.transform z hz

/-- The action on the transported section model. -/
def target (i : R.Pair) : (R.Q i).RealizedAction B.ξ (R.groupQ i) :=
  Classical.choice (h.transfer F G (R.P i.1) (R.Q i) B.θ i.2.rep (R.transport i)
    (R.groupP i.1) (R.groupP_eq i.1) B.ω B.ξ (R.trivial i.1) R.rational R.continuous
    B.continuous_ξ B.normOne (transform (D := D) i.2.rep)).2.1

/-- Realize the pointwise transfer on the two selected section models. -/
def transfer (i : R.Pair) : {T : (R.P i.1).Space ≃ₗᵢ[ℂ] (R.Q i).Space //
    RealizesTransfer B.θ B.ω (R.groupP i.1) (R.trivial i.1) i.2.rep B.a
      (R.source h i.1).R (R.target h i).R T} := by
  have e := (h.transfer F G (R.P i.1) (R.Q i) B.θ i.2.rep (R.transport i)
    (R.groupP i.1) (R.groupP_eq i.1) B.ω B.ξ (R.trivial i.1) R.rational R.continuous
    B.continuous_ξ B.normOne (transform (D := D) i.2.rep)).2.2 (R.source h i.1) (R.target h i)
  exact ⟨e.choose B.a, e.choose_spec.1 B.a⟩

variable (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

/-- Install the actual actions and the selection on the induced spaces. -/
def data : StandardTermsData D B.θ B.ω B.a R.levi where
  proper l := ((h.heights (R.P l) B.θ R.geometric).1).mpr (R.proper l)
  M := R.M
  P := R.P
  Q := R.Q
  compatible i := (R.transport i).compatible
  leviImage _ := rfl
  radical _ := rfl
  conjugate := R.conjugate
  ξ := B.ξ
  continuous := B.continuous_ξ
  ρP l := (R.source h l).ρ
  ρQ i := (R.target h i).ρ
  rightP l := (R.source h l).right
  rightQ i := (R.target h i).right
  trivial_ω := R.trivial
  RP l := (R.source h l).R
  RQ i := (R.target h i).R
  transferOp i := (R.transfer h i).val
  realizes i := (R.transfer h i).property
  selected l := s.parts L V (characterTwist (R.source h l).ρ B.ξ)
    (norm_characterTwist (R.source h l).right.norm B.ξ)

/-- The actual proper terms, with the standard global intertwining operators at zero. -/
def terms : ProperTerms μ B.θ B.ω B.a Γ R.levi
    (fun l => (R.P l).Space) (fun i => (R.Q i).Space) :=
  let e := h.standard (R.data h s L V) μ
  (R.data h s L V).assemble μ e.choose e.choose_spec.choose

theorem terms_standard (i : R.Pair) : (R.Q i).IsStandardAtZero (R.P i.1)
    ((R.terms h s L V).intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space) :=
  (h.standard (R.data h s L V) μ).choose_spec.choose_spec i

theorem selected_terms : selected s L V B (R.terms h s L V) = R.terms h s L V := rfl

end ProperFamily

end Langlands.Stabilization.Spectral
