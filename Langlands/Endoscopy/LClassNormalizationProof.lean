import Langlands.Endoscopy.LClassNormalization
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.Endoscopy.Parameter.LocalWeilDeligneProof
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Langlands.ClassFieldTheory.Local.WeilReciprocityUniquenessProof

/-! # Transport of local GL normalization through geometric coordinates -/

noncomputable section
namespace Langlands.Endoscopy.GLNormalization
open Parameter Parameter.LocalKind Correspondence Weil.Local WeilDeligneRepresentation
open LocalFactor LocalFactor.CommonClosure
universe uF uP uA
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

theorem localWDClass_dual_eq (n : ℕ+) (X : LocalLClass F n) :
    localWDClass.{uF,uP} F n (dualLClass X) = parameterDual F (localWDClass F n X) := by
  apply parameterForget_injective
  rw [parameterForget_dual]
  exact localWDClass_dual.{uF,uP} F n X

theorem factorsOnDuals : FactorsOnDuals.{uF,uP} F := by
  intro m n X Y
  dsimp only [geometricPair]
  erw [localWDClass_tensor.{uF,uP} F m n (dualLClass X) (dualLClass Y),
    localWDClass_dual_eq.{uF,uP} F m X,
    localWDClass_dual_eq.{uF,uP} F n Y, parameterForget_dual, parameterForget_dual]
  unfold artinPairL
  rw [dualClass_tensorClass]
  exact ⟨rfl, rfl, fun _ _ _ _ _ => Iff.rfl⟩

private theorem character_unique {χ : localWeilGroup F →* ℂˣ}
    {D E : WeilDeligneClass.{uF,uP} F 1}
    (h : IsRankOneParameterCharacter F χ D) (k : IsRankOneParameterCharacter F χ E) : D = E := by
  obtain ⟨A,hA,⟨a⟩⟩ := h
  obtain ⟨B,hB,⟨b⟩⟩ := k
  apply parameterForget_injective
  rw [← hA, ← hB]
  exact (classOf_eq_iff _ _).mpr ⟨a.symm.trans b⟩

theorem operationsOnL {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (h₁ : RankOneCompatibility F e c) (ht : TwistCompatibility F e c)
    (hd : DeterminantCompatibility F e c) (hv : DualCompatibility F c) : OperationsOnL F e c := by
  refine ⟨fun χ => ?_, fun n X χ => ?_, fun n X w => ?_, fun n X => ?_⟩
  · obtain ⟨D, hD, hπ⟩ := h₁ χ
    rw [character_unique F hD
      (localWDClass_character.{uF,uP} F (RankOne.weilCharacter F e χ))] at hπ
    exact hπ
  · obtain ⟨E, hE, hπ⟩ := ht n (localWDClass F n X) χ
    have heq : E = localWDClass F n (twistLClass (RankOne.weilCharacter F e χ) X) := by
      apply parameterForget_injective
      exact hE.trans
        (localWDClass_twist.{uF,uP} F n (RankOne.weilCharacter F e χ) X).symm
    subst E
    exact hπ
  · rw [← localWDClass_determinant.{uF,uP} F n X]
    exact hd n (localWDClass F n X) w
  · obtain ⟨E, hE, hπ⟩ := hv n (localWDClass F n X)
    have heq : E = localWDClass F n (dualLClass X) := by
      apply parameterForget_injective
      exact hE.trans (localWDClass_dual.{uF,uP} F n X).symm
    subst E
    exact hπ

/-- Use the very same witnesses at the two dual pairs to obtain the Artin clause. -/
theorem factorsOnL {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (h : FullFactorCompatibility F e c) : FactorsOnL F e c := by
  obtain ⟨hL, eC, ε, hε, hb, hE⟩ := h
  refine ⟨eC, ε, hε, hb, ?_⟩
  intro ψ r t X Y
  let D := localWDClass.{uF,uP} F r.succPNat X
  let E := localWDClass.{uF,uP} F t.succPNat Y
  refine ⟨hL ψ r t D E, hE ψ r t D E, ?_⟩
  obtain ⟨hμ, hP⟩ := hL ψ r t (parameterDual F D) (parameterDual F E)
  refine ⟨hμ, fun μ hμ => ?_⟩
  obtain ⟨P,hπ,hp⟩ := hP μ hμ
  obtain ⟨z,hτ,hz⟩ := (hE ψ r t (parameterDual F D) (parameterDual F E)).2 μ hμ
  rw [parameterForget_dual, parameterForget_dual] at hp hz
  refine ⟨P,z,hπ,?_,hτ,hz⟩
  rw [artinPairL, dualClass_tensorClass]
  exact hp

theorem onLClasses_bijective {c : FullMap.{uF,uP,uA} F} (h : RankwiseBijective F c) (n : ℕ+) :
    Function.Bijective (onLClasses F c n) := (h n).comp (localWDClassStatement p F n)

theorem localWDClass_recL {c : FullMap.{uF,uP,uA} F} (h : RankwiseBijective F c)
    (n : ℕ+) (π : AutomorphicClass.{uF,uA} F n) :
    localWDClass F n (recL F c (onLClasses_bijective F h) n π) = recGL F c h n π := by
  apply (h n).injective
  exact ((recL F c (onLClasses_bijective F h) n).symm_apply_apply π).trans
    ((recGL F c h n).symm_apply_apply π).symm

theorem comparisonOnL {c : FullMap.{uF,uP,uA} F} (hc : IsFullCorrespondence F c)
    (h : Comparison F c hc) : ComparisonOnL F c := by
  obtain ⟨ha, ⟨e, he, hs⟩, hv, hi⟩ := h
  obtain ⟨d, hd, h₁, hδ, ht, hf⟩ := hc.2.2
  obtain ⟨a, hae, ha₁, _, hat, haδ⟩ := ha.2.2
  have hde := LocalClassField.geometricWeilReciprocityUniqueness p F F.canonicalTopologicalData d e hd he
  have hae' := LocalClassField.geometricWeilReciprocityUniqueness p F F.canonicalTopologicalData a e hae he
  subst d a
  refine ⟨onLClasses_bijective F hc.1, onLClasses_bijective F ha.1, e, he, hs,
    operationsOnL F h₁ ht hδ hc.2.1,
    operationsOnL F ha₁ hat haδ ha.2.1,
    factorsOnL F hf, fun n X => ⟨?_, hv n (localWDClass F n X)⟩, fun n π => ⟨?_, ?_⟩⟩
  · exact congrArg (c n) (localWDClass_dual_eq.{uF,uP} F n X).symm
  · apply localWDClass_injective.{uF,uP} F n
    rw [localWDClass_dual_eq.{uF,uP} F, localWDClass_recL, localWDClass_recL]
    exact (hi n π).1
  · intro τ hτ
    apply localWDClass_injective.{uF,uP} F n
    rw [localWDClass_recL, localWDClass_recL]
    exact (hi n π).2 τ hτ

theorem lClassNormalizationStatement : LClassNormalizationStatement.{uF,uP,uA} := by
  intro p hp F
  exact ⟨factorsOnDuals F, fun c hc => comparisonOnL F hc (normalization F c hc)⟩

end Langlands.Endoscopy.GLNormalization
