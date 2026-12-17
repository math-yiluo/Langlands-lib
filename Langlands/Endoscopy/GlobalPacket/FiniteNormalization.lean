import Langlands.Endoscopy.GlobalPacket.PairData
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.Correspondence.AutomorphicPairFactors

/-! # The same finite epsilon datum in both GL normalizations -/

noncomputable section
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Correspondence Langlands.Weil.Local Langlands.WeilDeligneRepresentation
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure GLNormalization
open Langlands.Global CompletionPadic CuspidalPairFunctionalEquation

universe u q d a

section
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (f : FullMap.{u,d,a} F) (hf : IsFullCorrespondence F f)
  (ha : IsArtinCorrespondence F (artinMap F f))
  (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,d} F)
  (hε : NonabelianSystem.IsSystem F eC ε)

/-- At fixed representations, both recGL maps give the same coefficient
and exponent for a common system and the same additive character. -/
def BothFactors (ψ : NontrivialAdditiveCharacter F) {r t : ℕ}
    (π : AutomorphicClass.{u,a} F r.succPNat) (τ : AutomorphicClass.{u,a} F t.succPNat)
    (z : ℂˣ × ℤ) : Prop :=
  IsArithmeticPairEpsilonFactor F eC ε hε ψ
    (parameterForget F (recGL F f hf.1 _ π)) (parameterForget F (recGL F f hf.1 _ τ)) z.1 z.2 ∧
  IsArtinPairEpsilon F eC ε hε ψ
    (parameterForget F (recGL F (artinMap F f) ha.1 _ π))
    (parameterForget F (recGL F (artinMap F f) ha.1 _ τ)) z

/-- One local system works for all ranks, all pairs, all nontrivial characters
and all their self-dual measures. -/
theorem common_system :
    ∃ (ha : IsArtinCorrespondence F (artinMap F f)) (e : ReciprocityCandidate F)
      (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,d} F)
      (hε : NonabelianSystem.IsSystem F eC ε),
      IsGeometricReciprocity F e ∧ IsBaseReciprocity F e eC ∧
      ∀ (ψ : NontrivialAdditiveCharacter F) (ν : LocalAdditiveHaarMeasure F),
        IsSelfDualMeasure F ψ ν → ∀ {r t : ℕ} (π : AutomorphicClass.{u,a} F r.succPNat)
          (τ : AutomorphicClass.{u,a} F t.succPNat) (z : ℂˣ × ℤ),
        IsAutomorphicPairEpsilonFactor F ψ ν π τ z → BothFactors F f hf ha eC ε hε ψ π τ z := by
  obtain ⟨ha, _, _, hrec⟩ := normalization F f hf
  obtain ⟨e, he, _, _, _, _, eC, ε, hε, hbase, compat⟩ := hf.2.2
  refine ⟨ha, e, eC, ε, hε, he, hbase, ?_⟩
  intro ψ ν hν r t π τ z hz
  have h := compat ψ r t (recGL F f hf.1 _ π) (recGL F f hf.1 _ τ)
  rw [apply_recGL F f hf.1 _ π, apply_recGL F f hf.1 _ τ] at h
  obtain ⟨z', hz', har⟩ := h.2 ν hν
  have heq := hz.unique hz'
  subst z'
  refine ⟨har, ?_⟩
  rw [(hrec _ π).1, (hrec _ τ).1, parameterForget_dual, parameterForget_dual,
      isArtinPairEpsilon_dual_iff]
  exact har

end

namespace PairData
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {m n : ℕ+} {x : FixedClass c m} {y : FixedClass c n} {A : AdditiveData E}
  (B : PairData.{u,q} A x y)

theorem finite_normalizations (w : FinitePlace E) (f : FullMap.{u,d,u} (padicField w))
    (hf : IsFullCorrespondence (padicField w) f) :
    let F := padicField w
    ∃ (ha : IsArtinCorrespondence F (artinMap F f)) (e : ReciprocityCandidate F)
      (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,d} F)
      (hε : NonabelianSystem.IsSystem F eC ε),
      IsGeometricReciprocity F e ∧ IsBaseReciprocity F e eC ∧
      BothFactors F f hf ha eC ε hε (B.choice.additive w) (localClass B.X.P B.X.h w)
        (localClass B.Y.P B.Y.h w) (B.choice.epsilon w) := by
  obtain ⟨ha,e,eC,ε,hε,he,hbase,h⟩ := common_system (padicField w) f hf
  exact ⟨ha,e,eC,ε,hε,he,hbase,h _ _ (B.choice.measure_spec w) _ _ _ (B.choice.epsilon_spec w)⟩

end PairData
end Langlands.Endoscopy.GlobalPacket
