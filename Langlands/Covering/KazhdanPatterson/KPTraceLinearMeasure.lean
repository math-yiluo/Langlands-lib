import Langlands.Covering.KazhdanPatterson.KPTraceLinearAction
import Langlands.Covering.KazhdanPatterson.KPTraceRationalSupport
import Langlands.TraceFormula.GeneralLinearEllipticCentralizerProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of the canonical norm one quotient measure to matrices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
open QuotientIntegration JacquetLanglands
local notation "G" => normOneSubgroup K GLG
local notation "Γ" => rationalNormOneSubgroup K GLG
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "p" => normOneAdelicHomeomorph K (r+1)
local notation "μ" => normOneRationalQuotientHaarMeasure K GLG
local notation "Q" => canonicalNormOneQuotientHomeomorph K GLG hGL

theorem kpTraceLinearAction.rational (x : G) : p x ∈ Δ ↔ x ∈ Γ := by
  let e₀ := GeneralLinearGroupPoints.rationalEquiv K (r+1)
  have he (q : RationalGroupPoints K GLG) :
      p (rationalNormOne K GLG q) = adelicDeterminantNormOnePoint K (r+1) (e₀ q) :=
    Subtype.ext (GeneralLinearGroupPoints.adelicHomeomorph_rational K (r+1) q)
  constructor
  · intro hx
    change ((p) x).val ∈ (AdelicGL.rational K (r+1)).range at hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨q, hq⟩ := e₀.surjective g
    refine ⟨q, (p).injective ?_⟩
    rw [he, hq]
    exact Subtype.ext hg
  · rintro ⟨q, rfl⟩
    exact ⟨e₀ q, (congrArg Subtype.val (he q)).symm⟩

variable (K r) in
/-- Change from the norm one rational quotient in group scheme coordinates to matrices. -/
def kpTraceLinearQuotientHomeomorph : NormOneRationalQuotient K GLG ≃ₜ LeftQuotient Δ :=
  Homeomorph.Quotient.congr (p).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Γ ↔ p y * (p x)⁻¹ ∈ Δ
    rw [← map_inv, ← map_mul]
    exact (kpTraceLinearAction.rational _).symm)

local notation "E" => kpTraceLinearQuotientHomeomorph K r
local notation "ν" => Measure.map E μ
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩

section
variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
local notation "δ" => Measure.map p (Measure.haar : Measure G)

theorem kpTraceLinearQuotientHomeomorph.compatible : IsCompatible Δ δ Measure.count ν := by
  have := AdelicGroupPoints.normOneHaarRightInvariant K GLG (hGL).smooth (hGL).connectedSpace
  let eΓ := subgroupContinuousMulEquiv p Γ Δ kpTraceLinearAction.rational
  have h := isCompatible_map_equiv p Γ Δ eΓ (fun _ => rfl) E (fun _ => rfl)
    Measure.haar Measure.count μ (normOneRationalQuotientHaarMeasure_isCompatible K GLG)
  have hcount : Measure.map eΓ (Measure.count : Measure Γ) = Measure.count := by
    ext S hS
    have hm : Measurable (eΓ : Γ → Δ) := eΓ.continuous.measurable
    rw [Measure.map_apply hm hS, Measure.count_apply (hm hS), Measure.count_apply hS,
      Set.encard_preimage_of_bijective eΓ.bijective]
  simpa only [hcount] using h

end

local notation "C" => canonicalRationalSubgroup K GLG
local notation "j" => Homeomorph.trans (Homeomorph.symm E) Q

theorem kpTraceLinearQuotientHomeomorph.preserving : MeasurePreserving j ν (canonicalMeasure K GLG) := by
  have h : MeasurePreserving (E).toMeasurableEquiv μ ν := ⟨(E).continuous.measurable,rfl⟩
  exact (measurePreserving_canonicalNormOneQuotientHomeomorph K GLG hGL).comp h.symm

theorem kpTraceLinearQuotientHomeomorph.translate (g : N) :
    (j) ∘ (rightTranslate Δ g) =
      (LeftCosetSpace.rightTranslate C ((e).symm g.val)) ∘ (j) := by
  have hm (y : G) : j (Quotient.mk (QuotientGroup.rightRel Δ) (p y)) =
      LeftCosetSpace.mk C y.val := by
    change Q ((E).symm (E (LeftCosetSpace.mk Γ y))) = _
    rw [Homeomorph.symm_apply_apply,coe_canonicalNormOneQuotientHomeomorph,normOneToQuotient_mk]
  obtain ⟨y,rfl⟩ := (p).surjective g
  funext q
  obtain ⟨q,rfl⟩ := (E).surjective q
  obtain ⟨x,rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  change j (Quotient.mk (QuotientGroup.rightRel Δ) (p x * p y)) =
    LeftCosetSpace.rightTranslate C ((e).symm (e y.val))
      (j (Quotient.mk (QuotientGroup.rightRel Δ) (p x)))
  rw [← map_mul,hm,hm,ContinuousMulEquiv.symm_apply_apply,LeftCosetSpace.rightTranslate_mk]
  rfl

end Langlands.KazhdanPatterson
