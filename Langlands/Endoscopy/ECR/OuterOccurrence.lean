import Langlands.Endoscopy.ECR.OrdinaryMultiplicity
import Langlands.Endoscopy.ECR.SeriesSelection

/-! # Detecting a prescribed outer type on the ordinary constituents -/

noncomputable section
namespace Langlands.Endoscopy.ECR.OccurrenceTest
open TwistedExtension ProductFactorization
universe a b u r w
variable {H : Type a} {K : Type b} [Group H] [Group K]
    {α : MulAut H} {β : MulAut K} {R : Type r} [AddCommGroup R] [Module ℂ R]
    {τ : Representation ℂ H R} (A : TwistedExtension α τ)

section Exchange
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (H × K) V}
    (T : TwistedExtension (MulEquiv.prodCongr α β) ρ) {S U : Subrepresentation ρ}
    (h : ∀ x ∈ S, T.op x ∈ U)

/-- Conjugate an intertwiner into one summand to obtain one into its partner. -/
private def across (f : τ.IntertwiningMap (S.toRepresentation.comp (MonoidHom.inl H K))) :
    τ.IntertwiningMap (U.toRepresentation.comp (MonoidHom.inl H K)) where
  toLinearMap := (T.op.toLinearMap ∘ₗ S.toSubmodule.subtype ∘ₗ f.toLinearMap ∘ₗ A.op.toLinearMap).codRestrict
    U.toSubmodule (fun x => h _ (f (A.op x)).property)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change T.op (f (A.op (τ g v))).val = ρ (g,1) (T.op (f (A.op v)).val)
    apply T.op.injective
    rw [T.involutive, T.intertwine, T.involutive, A.intertwine, f.isIntertwining]
    change ρ (α g,1) (f (A.op v)).val = ρ (α g,β 1) (f (A.op v)).val
    rw [map_one]

include A T h in
private theorem move_nontrivial
    (hn : Nontrivial (τ.IntertwiningMap (S.toRepresentation.comp (MonoidHom.inl H K)))) :
    Nontrivial (τ.IntertwiningMap (U.toRepresentation.comp (MonoidHom.inl H K))) := by
  apply Function.Injective.nontrivial (f := across A T h)
  intro f g e
  ext v
  obtain ⟨x,rfl⟩ := A.op.surjective v
  apply T.op.injective
  exact congrArg (fun z : τ.IntertwiningMap (U.toRepresentation.comp (MonoidHom.inl H K)) =>
    (z x).val) e

end Exchange

variable [TopologicalSpace H] [TopologicalSpace K]

/-- Occurrence after restricting an ordinary constituent to the outer factor. -/
def outerType (K : Type b) [Group K] [TopologicalSpace K] (τ : Representation ℂ H R) :
    OccurrenceTest.{max a b,u} (H × K) where
  accepts B := Nontrivial (τ.IntertwiningMap (B.representation.comp (MonoidHom.inl H K)))
  invariant e _h := (middleCongr τ e).toLinearEquiv.injective.nontrivial

include A in
theorem outer_symmetric (β : MulAut K) :
    (outerType.{a,b,u} K τ).Symmetric (MulEquiv.prodCongr α β) := by
  intro x
  exact ⟨move_nontrivial A x.twist x.pair.forward, move_nontrivial A x.twist x.pair.backward⟩

variable {W : Type w} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ K W)

/-- The ordinary multiplicity representation for the outer type has a prescribed class. -/
def middleType (τ : Representation ℂ H R) (π : Representation ℂ K W) :
    OccurrenceTest.{max a b,u} (H × K) where
  accepts B := Nonempty (π.Equiv (multiplicityRepresentation B.representation τ))
  invariant e h := ⟨h.some.trans (middleCongr τ e)⟩

theorem middle_implies_outer (hi : π.IsIrreducible) {B : SmoothRep.{0,max a b,u} ℂ (H × K)}
    (h : (middleType τ π).accepts B) : (outerType K τ).accepts B := by
  let := hi
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) π.asModule
  exact h.some.toLinearEquiv.injective.nontrivial

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    (x : Fixed.{max a b,u} (MulEquiv.prodCongr α β))

include ha hi in
theorem outer_fixed : (outerType K τ).accepts x.rep ↔ Nonempty (τ.Equiv x.piece.σ) := by
  constructor
  · intro h
    by_contra he
    exact (not_nontrivial_iff_subsingleton.mpr (x.piece.absent hi he)) h
  · rintro ⟨e⟩
    let := x.model.simpleRight
    let : Nontrivial x.piece.W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) x.model.π.asModule
    exact (MiddleIdentification.equiv (x.piece.reindex e) ha hi).toLinearEquiv.injective.nontrivial

include ha hi in
theorem middle_fixed (e : τ.Equiv x.piece.σ) :
    (middleType τ π).accepts x.rep ↔ Nonempty (π.Equiv x.piece.π) := by
  let d := MiddleIdentification.equiv (x.piece.reindex e) ha hi
  exact ⟨fun h => ⟨h.some.trans d.symm⟩,fun h => ⟨h.some.trans d⟩⟩

end Langlands.Endoscopy.ECR.OccurrenceTest
