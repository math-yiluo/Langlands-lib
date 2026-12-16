import Langlands.Endoscopy.ECR.MiddleIdentification

/-! # The middle twisted character of a tensor constituent -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open ProductFactorization MixedProductTensor BaseChange HarmonicAnalysis MeasureTheory
open scoped TensorProduct
universe a b u v w r s

variable {H : Type a} {K : Type b} [Group H] [Group K] [TopologicalSpace K]

/-- A constituent with a chosen decomposition on the ordinary group. Its
extension is given on the whole tensor constituent. -/
structure TensorPiece (α : MulAut H) (β : MulAut K) where
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  S : Type v
  [addS : AddCommGroup S]
  [modS : Module ℂ S]
  W : Type w
  [addW : AddCommGroup W]
  [modW : Module ℂ W]
  ρ : Representation ℂ (H × K) V
  T : TwistedExtension (MulEquiv.prodCongr α β) ρ
  σ : Representation ℂ H S
  π : Representation ℂ K W
  simple : σ.IsIrreducible
  adm : IsAdmissible π
  tensor : (external σ π).Equiv ρ

attribute [instance] TensorPiece.addV TensorPiece.modV TensorPiece.addS TensorPiece.modS
  TensorPiece.addW TensorPiece.modW

namespace TensorPiece
variable {α : MulAut H} {β : MulAut K} (B : TensorPiece.{a,b,u,v,w} α β)
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}

/-- A choice of equivalence on the first factor suffices to identify the
ordinary tensor with the selected outer type. -/
def reindex (e : τ.Equiv B.σ) : (external τ B.π).Equiv B.ρ := by
  refine Representation.Equiv.trans (σ := external B.σ B.π) ?_ B.tensor
  refine Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ B.W)) ?_
  intro g
  apply TensorProduct.ext'
  intro x y
  exact congrArg (fun z => z ⊗ₜ[ℂ] B.π g.2 y) (e.toIntertwiningMap.isIntertwining _ _ g.1 x)

theorem absent (hi : τ.IsIrreducible) (hne : ¬ Nonempty (τ.Equiv B.σ)) :
    Subsingleton (τ.IntertwiningMap (B.ρ.comp (MonoidHom.inl H K))) := by
  have h := MiddleIdentification.no_match B.tensor B.simple hi hne
  exact ⟨fun f g => (h f).trans (h g).symm⟩

variable [TopologicalSpace H]

theorem admissible (ha : IsAdmissible τ) (hi : τ.IsIrreducible) :
    IsAdmissible (multiplicityRepresentation B.ρ τ) := by
  by_cases he : Nonempty (τ.Equiv B.σ)
  · exact MiddleIdentification.admissible ha hi B.adm (B.reindex he.some)
  let := B.absent hi he
  constructor
  · intro f
    exact ⟨⊤, (Subsingleton.elim f 0).symm ▸ Submodule.zero_mem _⟩
  · intro L
    infer_instance

variable [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (A : TwistedExtension α τ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

/-- Distribution on the middle twisted component after selecting the outer type. -/
def character : Distribution K :=
  twistedDistribution μ (multiplicityRepresentation B.ρ τ) (B.admissible ha hi)
    (B.T.middle A).op.toLinearMap

theorem character_zero (hne : ¬ Nonempty (τ.Equiv B.σ)) : B.character μ A ha hi = 0 := by
  let := B.absent hi hne
  have hz : (B.T.middle A).op.toLinearMap = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [character, hz]
  simpa only [zero_smul] using twistedDistribution_smul μ _ (B.admissible ha hi) 0 0

/-- The ordinary tensor identification determines the distribution up to sign. -/
theorem character_signed {U : Type s} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ K U} (L : TwistedExtension β π)
    (hp : IsAdmissible π) (hir : π.IsIrreducible) (e : τ.Equiv B.σ) (d : π.Equiv B.π) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ B.character μ A ha hi =
      ε • twistedDistribution μ π hp L.op.toLinearMap :=
  L.signed μ (B.T.middle A) hp hir (B.admissible ha hi)
    (d.trans (MiddleIdentification.equiv (B.reindex e) ha hi))

variable {I : Type*} [Fintype I] (P : I → TensorPiece.{a,b,u,v,w} α β)

/-- A family with no occurrence of the selected type gives the zero distribution. -/
theorem sum_zero (hn : ∀ i, ¬ Nonempty (τ.Equiv (P i).σ)) :
    ∑ i, (P i).character μ A ha hi = 0 :=
  Finset.sum_eq_zero fun i _ => (P i).character_zero μ A ha hi (hn i)

/-- With at most one possible occurrence, all other terms drop out of the sum. -/
theorem sum_single (i : I) (hn : ∀ j, j ≠ i → ¬ Nonempty (τ.Equiv (P j).σ)) :
    ∑ j, (P j).character μ A ha hi = (P i).character μ A ha hi := by
  apply Fintype.sum_eq_single i
  exact fun j hj => (P j).character_zero μ A ha hi (hn j hj)

theorem sum_signed {U : Type s} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ K U} (L : TwistedExtension β π)
    (hp : IsAdmissible π) (hir : π.IsIrreducible) (i : I)
    (e : τ.Equiv (P i).σ) (d : π.Equiv (P i).π)
    (hn : ∀ j, j ≠ i → ¬ Nonempty (τ.Equiv (P j).σ)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∑ j, (P j).character μ A ha hi =
      ε • twistedDistribution μ π hp L.op.toLinearMap := by
  rw [sum_single μ A ha hi P i hn]
  exact (P i).character_signed μ A ha hi L hp hir e d

end TensorPiece
end Langlands.Endoscopy.ECR
