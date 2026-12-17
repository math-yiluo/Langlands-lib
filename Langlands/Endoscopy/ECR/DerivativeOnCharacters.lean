import Langlands.Endoscopy.ECR.JacquetOnCharacters
import Langlands.Endoscopy.ECR.TwistedDerivative

/-! # The linear twisted derivative and its image in the finite character span -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
universe a b u v w r

section Product
variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] {α : MulAut H} {β : MulAut K}
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}
    {A : TwistedExtension α τ} {ha : IsAdmissible τ} {hi : τ.IsIrreducible}
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {ν : Measure (H × K)} [ν.IsHaarMeasure] {μ : Measure K}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (L : Selector.{a,b,w,w,w,r} β ν μ A ha hi)

theorem Selector.mapsTo : Set.MapsTo L.eval (traceSpan.{max a b,w} (MulEquiv.prodCongr α β) ν)
    (traceSpan.{b,w} β μ) := by
  change traceSpan.{max a b,w} (MulEquiv.prodCongr α β) ν ≤ (traceSpan.{b,w} β μ).comap L.eval
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change L.eval (X.piece.total ν X.adm) ∈ _
  rw [L.apply_total X.piece X.adm X.simple]
  by_cases h : Nonempty (τ.Equiv X.piece.σ)
  · let j := MiddleIdentification.equiv (X.piece.reindex h.some) ha hi
    let W := (X.piece.T.middle A).transport j.symm
    let Y : Fixed.{b,w} β := ⟨SmoothRep.of X.model.π X.model.admRight.1,
      X.model.admRight,X.model.simpleRight,W⟩
    obtain ⟨z,_,hz⟩ := X.piece.character_signed μ A ha hi W X.model.admRight X.model.simpleRight
      h.some (Representation.Equiv.refl _)
    rw [hz]
    exact Submodule.smul_mem _ z (Y.trace_mem μ)
  · rw [X.piece.character_zero μ A ha hi h]
    exact Submodule.zero_mem _

end Product
namespace SymmetricBlocks

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    (η : Measure (GeneralLinear (d+m+d) E.Carrier)) [η.IsHaarMeasure]

local notation "G" => GeneralLinear (d+m+d) E.Carrier
local notation "M" => GeneralLinear m E.Carrier
local notation "θ" => glTwist σ (d+m+d) hσ

/-- The derivative on finite twisted characters, extended linearly to the ambient distributions. -/
def characterDerivative : Distribution G →ₗ[ℂ] Distribution M :=
  (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).eval.comp
    (JacquetOperator.ofSymmetric.{u,v,w} σ hσ hc hd ν η).eval

theorem characterDerivative_mapsTo : Set.MapsTo (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η) (traceSpan.{v,w} θ η)
    (traceSpan.{v,w} (glTwist σ m hσ) μ) :=
  (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).mapsTo.comp
    (JacquetOperator.ofSymmetric.{u,v,w} σ hσ hc hd ν η).mapsTo

theorem characterDerivative_fixed (X : Fixed.{v,w} θ) :
    (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η) (X.trace η) = derivative σ hσ hc τ ha hi ν μ hd X.rep X.twist
      (SmoothRep.hasFiniteLength_of_isIrreducible X.simple) := by
  rw [characterDerivative, LinearMap.comp_apply, JacquetOperator.fixed]
  rfl

theorem characterDerivative_simple (B : SmoothRep.{0,v,w} ℂ G)
    (T : TwistedExtension θ B.representation) (hb : B.IsAdmissible) (hj : B.IsIrreducible) :
    (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η) (twistedDistribution η B.representation hb T.op.toLinearMap) =
      derivative σ hσ hc τ ha hi ν μ hd B T (SmoothRep.hasFiniteLength_of_isIrreducible hj) :=
  characterDerivative_fixed σ hσ hc τ ha hi ν μ hd η ⟨B,hb,hj,T⟩

theorem characterDerivative_independent (ν' : Measure (Product d m E.Carrier)) [ν'.IsHaarMeasure] :
    Set.EqOn (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η) (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν' μ hd η) (traceSpan.{v,w} θ η) := by
  apply LinearMap.eqOn_span'
  rintro _ ⟨X,rfl⟩
  rw [characterDerivative_fixed,characterDerivative_fixed]
  exact derivative_independent σ hσ hc τ ha hi ν μ hd X.rep X.twist _ ν'

end SymmetricBlocks
end Langlands.Endoscopy.ECR
