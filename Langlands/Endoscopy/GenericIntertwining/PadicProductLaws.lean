import Langlands.Endoscopy.GenericIntertwining.PadicMeromorphicProductStatement
import Langlands.Correspondence.RankOneEpsilonFieldTransport
import Langlands.Endoscopy.GenericIntertwining.UnramifiedFlatProof
import Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact
import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof

/-! # Input and conclusion for the p-adic classical Weyl product formula -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

section
open ArthurNormalization Aubert.General

variable {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G}

/-- The source cover and chamber distance give flat sections and finite sets
of separating root Levis, including the set for the middle arrow. -/
theorem LiftProduct.twist_flat_and_separating_finite {α : Type*} (std : α → Parabolic G) {i j l : α}
    {r : Lift (std i) (std j)} {s : Lift (std j) (std l)} {t : Lift (std i) (std l)}
    (p : LiftProduct r s t)
    (π : Representation ℂ (std i).M V) {n : ℕ}
    (H : (std i).M →* Multiplicative (Fin n → ℤ)) (q : ℝ)
    (hH : Continuous H)
    (hstd : ∀ i, IsClosed ((std i).P : Set G) ∧ Continuous (std i).split.projection)
    (hK : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hIw : ∀ Q ∈ parabolicsWithLevi std (std i).M,
      ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hC : ChamberDistance (parabolicsWithLevi std (std i).M) (chamberDistance std (std i).M)) :
    (∀ Q ∈ parabolicsWithLevi std (std i).M, Q.HasFlatExtensions K (unramifiedTwist π H q)) ∧
      (separatingLevis std (std i).M (std i).toLevi r.pullback).Finite ∧
      (separatingLevis std (std j).M (std j).toLevi s.pullback).Finite ∧
      (separatingLevis std (std i).M (std i).toLevi t.pullback).Finite := by
  obtain ⟨hD, hR⟩ := arrow_parabolics std i j r
  have hT := (arrow_parabolics std i l t).2
  refine ⟨?_, separatingLevis_finite hC hD hR, ?_, separatingLevis_finite hC hD hT⟩
  · exact fun Q hQ => unramifiedFlat Q K π H q hKo (hIw Q hQ)
      (parabolicsWithLevi_valuation_projection_eq_one std _ H hH hstd hK Q hQ)
  · have hb := bijOn_separatingLevis std r.rep
      (Q := r.pullback) (Q' := t.pullback) (Q₁ := (std j).toLevi) (Q₁' := s.pullback)
      (conjugateSubgroup_eq_of_forall r.carries)
      (conjugateSubgroup_eq_of_forall r.transports_pullback.parabolic)
      (conjugateSubgroup_eq_of_forall p.transports_pullback.parabolic)
    rw [← hb.image_eq]
    exact (separatingLevis_finite hC hR hT).image _

end

section
open Aubert.General

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {D E H : Parabolic G} {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
  {r : Lift D E} {s : Lift E H} {t : Lift D H}

/-- The source same-Levi laws at imaginary parameters for the chosen values. -/
def SameLeviFamily.SourceAxisLaws {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (σ : (ι → ℂ) → Representation ℂ M V) (I : ∀ z, SameLeviFamily M (σ z))
    (R : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
    (∀ Q ∈ S, ∀ f : Q.toParabolic.sections (σ z),
      SameLeviFamily.normalizedValue K S σ I R z Q Q f = f) ∧
    (SameLeviFamily.normalizedValue K S σ I R z).MultiplicativeOn S

/-- Product on regular values with three analytic germs, and a common dense
open set for the product of quotients and the source diagonal identity. -/
def LiftProduct.IsMeromorphicProduct (p : LiftProduct r s t) (K : Subgroup G)
    (S : Set (LeviParabolic D.M)) (T : Set (LeviParabolic E.M))
    (σ : (ι → ℂ) → Representation ℂ D.M V)
    (I : ∀ z, SameLeviFamily D.M (σ z)) (I' : ∀ z, SameLeviFamily E.M (r.act (σ z)))
    (R : (ι → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (R' : (ι → ℂ) → LeviParabolic E.M → LeviParabolic E.M → ℂ)
    (c₁ c₂ c : (ι → ℂ) → ℂ) : Prop :=
  let τ := fun z => r.act (σ z)
  let product := fun z (B : SameLeviFamily D.M (σ z)) (B' : SameLeviFamily E.M (τ z)) =>
    t.normalizedOperator (σ z) B (c z) = (H.map (p.cast (σ z))).comp
      ((s.normalizedOperator (τ z) B' (c₂ z)).comp (r.normalizedOperator (σ z) B (c₁ z)))
  (∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
    product z (SameLeviFamily.normalizedValue K S σ I R z) (SameLeviFamily.normalizedValue K T τ I' R' z) ∧
    r.HasNormalizedGerm K S σ I R c₁ z ∧ s.HasNormalizedGerm K T τ I' R' c₂ z ∧
    t.HasNormalizedGerm K S σ I R c z) ∧
  (∃ O : Set (ι → ℂ), IsOpen O ∧ Dense O ∧ ∀ z ∈ O,
    product z (fun Q Q' => (R z Q Q')⁻¹ • I z Q Q') (fun Q Q' => (R' z Q Q')⁻¹ • I' z Q Q') ∧
    ∀ f : D.sections (σ z), ((R z D.toLevi D.toLevi)⁻¹ • I z D.toLevi D.toLevi) f = f)

end

section
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open Correspondence LocalFactor.PadicAbelian
universe u v

/-- The self-dual ground-field measure corresponding to the one used for local constants. -/
def PadicClassical.Constants.groundMeasure {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)}
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ) :
    SelfDualHaar F.canonicalTopologicalData ((baseFieldAdditiveCharacterEquiv F).symm ψ) :=
  ⟨(baseFieldHaarMeasureEquiv F).symm C.μ.val,
    (isSelfDual_of_isBaseCharacter_iff F _ ψ
      ((isBaseCharacter_iff_eq_baseFieldAdditiveCharacterEquiv F _ ψ).2
        (Equiv.apply_symm_apply _ ψ).symm) _).1 C.μ.property⟩
end

end Langlands.Endoscopy.GenericIntertwining
