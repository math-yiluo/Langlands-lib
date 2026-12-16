import Langlands.Endoscopy.ECR.OuterOccurrence
import Langlands.Representation.Smooth.Factorization.CyclicExtractionProof

/-! # Changing the model of the type selected on the outer factors -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open ProductFactorization TwistedExtension MeasureTheory BaseChange
universe a b r s w u v l
variable {H : Type a} {K : Type b} [Group H] [Group K] {α : MulAut H} {β : MulAut K}
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}
    {S : Type s} [AddCommGroup S] [Module ℂ S] {σ : Representation ℂ H S}
    (e : τ.Equiv σ) (A : TwistedExtension α τ)

namespace TwistedExtension
variable {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (H × K) V)

/-- Precomposition by the inverse equivalence changes the source of the intertwiner. -/
def pre : (multiplicityRepresentation ρ τ).IntertwiningMap (multiplicityRepresentation ρ σ) where
  toLinearMap := {
    toFun f := f.comp e.symm.toIntertwiningMap
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  isIntertwining' _ := rfl

def preEquiv : (multiplicityRepresentation ρ τ).Equiv (multiplicityRepresentation ρ σ) :=
  (pre e ρ).ofBijective (by
    have h : Function.LeftInverse (pre e.symm ρ) (pre e ρ) := by
      intro f
      ext x
      exact congrArg f (e.symm_apply_apply x)
    refine ⟨h.injective,fun f => ⟨pre e.symm ρ f, ?_⟩⟩
    ext x
    exact congrArg f (e.apply_symm_apply x))

variable {ρ} (T : TwistedExtension (MulEquiv.prodCongr α β) ρ)

theorem preEquiv_op (f : τ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) :
    preEquiv e ρ ((T.middle A).op f) = (T.middle (A.transport e)).op (preEquiv e ρ f) := by
  ext x
  change T.op (f (A.op (e.symm x))) = T.op (f (e.symm (e (A.op (e.symm x)))))
  rw [e.symm_apply_apply]

end TwistedExtension

variable [TopologicalSpace H] [TopologicalSpace K]

namespace OccurrenceTest
private theorem eq_of_accepts {P Q : OccurrenceTest.{a,u} H}
    (h : ∀ B, P.accepts B ↔ Q.accepts B) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext fun B => propext (h B)

include e in
theorem outerType_congr (K : Type b) [Group K] [TopologicalSpace K] :
    outerType.{a,b,u} K τ = outerType K σ := by
  apply eq_of_accepts
  intro B
  let j := preEquiv e B.representation
  simp only [outerType]
  exact ⟨fun h => j.toLinearEquiv.injective.nontrivial,
    fun h => j.symm.toLinearEquiv.injective.nontrivial⟩

include e in
theorem middleType_congr {W : Type l} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ K W) :
    middleType.{a,b,u} τ π = middleType σ π := by
  apply eq_of_accepts
  intro B
  let j := preEquiv e B.representation
  exact ⟨fun h => ⟨h.some.trans j⟩, fun h => ⟨h.some.trans j.symm⟩⟩

end OccurrenceTest

variable [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

theorem TensorPiece.character_outer (B : TensorPiece.{a,b,u,v,w} α β) :
    B.character μ A ha hi = B.character μ (A.transport e) (isAdmissible_of_equiv e ha)
      (CyclicExtraction.irreducible_of_equiv e hi) := by
  exact twistedDistribution_eq_of_equivariant μ _ (B.admissible ha hi) _
    (B.admissible (isAdmissible_of_equiv e ha) (CyclicExtraction.irreducible_of_equiv e hi)) _ _
    (preEquiv e B.ρ).toLinearEquiv
    (fun g v => (preEquiv e B.ρ).toIntertwiningMap.isIntertwining _ _ g v)
    (preEquiv_op e A B.T)

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {ν : Measure (H × K)} [ν.IsHaarMeasure] {μ A ha hi}

/-- The same linear map is a selector for the transported type. -/
def Selector.changeOuter (J : Selector.{a,b,u,v,w,r} β ν μ A ha hi) :
    Selector.{a,b,u,v,w,s} β ν μ (A.transport e) (isAdmissible_of_equiv e ha)
      (CyclicExtraction.irreducible_of_equiv e hi) where
  eval := J.eval
  apply_total B hb h := (J.apply_total B hb h).trans (B.character_outer e A μ ha hi)

end Langlands.Endoscopy.ECR
