import Langlands.Endoscopy.CoTempered.MixedLabel
import Langlands.Endoscopy.CoTempered.MixedShift
import Langlands.Endoscopy.CoTempered.MixedTailFamily
import Langlands.Endoscopy.CoTempered.MixedEnlargementFamily
import Langlands.Endoscopy.CoTempered.MixedNeighbors
import Langlands.Endoscopy.CoTempered.MixedDescent

/-! # Identifying the two tempered labels in AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedReplacement MixedEndpoint MixedTail
universe u g r i o w v j a h k l g₀ r₀ g₁ r₁ f

namespace MixedLabel
variable {W : Type w} [DecidableEq W]

/-- The marked mixed quotients and the standard modules on the two tempered
packets. The two positive Jacquet occurrences are read on the original
representations. Only the one away from the string is needed upstairs. -/
structure FamilyData (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀)
    (Z : JacquetSpectrum.{w,v,a} W) (L : Module.End ℕ (Z.U →₀ ℕ)) (dual : W → W)
    (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block) (σ σ' τ : Z.Rep)
    (K : JacquetMark.{u,g,r,i,o,w,v,j} Z.system X σ) where
  criterion : Z.system.Criterion
  values : ∀ c e, (c,e) ∈ X.φ₀ → X.p₀ c e = Z.system.cotValue σ c e
  selfDual : ∀ z ∈ X.φ₀, dual z.1 = z.1
  base : MixedTail.FamilyData.{w,v,a,h,k,l,g₀,r₀,g₁,r₁} Z C σ L
  enlarged : (X.block ≠ C.ρ ∨ X.D.b < C.d) →
    ∀ B : StarChain (X.φ₀ + Multiset.replicate 2 (X.block,X.D.b))
      (Z.system.cotValue (K.T.dual K.summand)),
    B.ρ = C.ρ → B.d = C.d → B.t = C.t → B.m = C.m → B.CaseC →
    Nonempty (MixedTail.FamilyData.{w,v,a,h,k,l,g₀,r₀,g₁,r₁} Z B (K.T.dual K.summand) L)
  T : Z.U
  η : Z.U
  temp : Z.U → Prop
  quotient : Z.Rep → Z.U → Prop
  unique : ∀ π π' z, quotient π z → quotient π' z → π = π'
  others : ∀ π, (Z.param π = natBlocks (MixedShift.replacement X C dual hρ hg).blocks.base ∨
    Z.param π = natBlocks (MixedShift.replacement X C dual hρ hg).blocks.base +
      Multiset.replicate 2 (X.block,X.D.b)) →
    ∀ z, L (atom (Z.code π)) z ≠ 0 → temp z ∨ quotient π z
  residual : quotient σ' T ∧ ¬ temp T
  ambient : quotient τ η ∧ ¬ temp η
  first : word Z C σ T ≠ 0
  second : (X.block ≠ C.ρ ∨ X.D.b < C.d) → word Z C (K.T.dual K.summand) η ≠ 0
  paramτ : Z.param τ = Z.param σ' + Multiset.replicate 2 (X.block,X.D.b)
  restrict : ∀ c e, (c,e) ∈ Z.param σ' → Z.gen τ c e = Z.gen σ' c e
  top : X.block = C.ρ → C.t ≤ X.D.b →
    AtTop.{u,w,v,a,h,k,l,f} Z C.ρ X.D.b C.d C.t L σ' τ T η

end MixedLabel

/-- The marked standard quotients have the labels required by Lemma 7.6.2,
including the neighbor tests and the derivative at coincident endpoints. -/
def MixedLabelFamilyStatement : Prop :=
  MixedReplacementStatement.{w} → MixedCharacterFamilyStatement.{w,v,g₁,r₁} →
  MixedTailFamilyStatement.{w,v,a,h,k,l,g₀,r₀,g₁,r₁} → MixedEnlargementFamilyStatement.{w,v,g₁,r₁} →
  MixedNeighborsStatement.{w,v,j} → MixedPointsStatement.{u,f} → HNTRunsStatement.{u,f} →
  MixedOccurrenceStatement.{u,f,a} → MixedGapStatement.{w,v,a,h,k,l} →
  MixedEndpointStatement.{w,v,a} → MixedDescentStatement.{u,f,w,v,a,h,k,l} →
  ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀)
    (Z : JacquetSpectrum.{w,v,a} W) (L : Module.End ℕ (Z.U →₀ ℕ)) (dual : W → W)
    (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block) (σ σ' τ : Z.Rep)
    (K : JacquetMark.{u,g,r,i,o,w,v,j} Z.system X σ), C.CaseC →
    MixedLabel.FamilyData.{u,g,r,i,o,w,v,j,a,h,k,l,g₀,r₀,g₁,r₁,f} X C Z L dual hρ hg σ σ' τ K →
    ∃ M : MixedShift.Data.{u,g,r,i,o,w,v,j} X C, M.dual = dual ∧ M.S = Z.system ∧
      HEq M.σ σ ∧ HEq M.σ' σ' ∧ HEq M.τ τ

#check MixedLabelFamilyStatement
end Langlands.Endoscopy.CoTempered
