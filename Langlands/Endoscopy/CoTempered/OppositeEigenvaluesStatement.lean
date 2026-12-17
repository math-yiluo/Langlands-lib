import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! # The two summands in the co-tempered intertwining relation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u v w

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- An internal direct sum with both subrepresentations nonzero. -/
structure TwoSummands (ρ : Representation ℂ G V) where
  part : Bool → Subrepresentation ρ
  compl : IsCompl (part false).toSubmodule (part true).toSubmodule
  nonzero : ∀ i, ∃ x ∈ (part i).toSubmodule, x ≠ 0

/-- Inclusion of a summand as a representation morphism. -/
def TwoSummands.incl (P : TwoSummands ρ) (i : Bool) :
    (P.part i).toRepresentation.IntertwiningMap ρ :=
  ⟨(P.part i).toSubmodule.subtype, fun _ => rfl⟩

/-- Scalar action on the indicated subspace. -/
def ActsBy (U : Submodule ℂ V) (A : Module.End ℂ V) (z : ℂ) : Prop :=
  ∀ x ∈ U, A x = z • x

/-- The part of the tempered relation used in AGIKMS Lemma 6.3.2. -/
def TemperedRelation (Q : TwoSummands σ) (R : σ.IntertwiningMap σ) (r : Bool → ℂ) : Prop :=
  (∀ i, ActsBy (Q.part i).toSubmodule R.toLinearMap (r i)) ∧ r true = -r false

/-- Linear transport from each tempered summand to its Aubert dual, after
identifying the dual of the whole induction with the co-tempered space.
Only the inclusion and its composite with the operator are prescribed. -/
structure AubertTransport (Q : TwoSummands σ) (P : TwoSummands ρ)
    (R : σ.IntertwiningMap σ) (B : V ≃ₗ[ℂ] V) where
  onHom : ∀ i, (Q.part i).toRepresentation.IntertwiningMap σ →ₗ[ℂ]
    ((P.part i).toSubmodule →ₗ[ℂ] V)
  incl : ∀ i, onHom i (Q.incl i) = (P.part i).toSubmodule.subtype
  comp : ∀ i, onHom i (R.comp (Q.incl i)) = B.toLinearMap.comp (P.part i).toSubmodule.subtype

/-- In the full even orthogonal case `false` denotes support in the identity
component and `true` in the other component. The group element exchanges them.
The transported operator can either preserve or exchange them. -/
structure SupportDecomposition (ρ : Representation ℂ G V) (B : V ≃ₗ[ℂ] V) where
  space : Bool → Submodule ℂ V
  compl : IsCompl (space false) (space true)
  swap : G
  exchange : ∀ b x, x ∈ space b → ρ swap x ∈ space (!b)
  perm : Equiv.Perm Bool
  permutes : ∀ b x, x ∈ space b → B x ∈ space (perm b)

/-- Corollary B.3.3(1) in the direction of the comparison on p. 108. -/
def OrdinaryProportionality (A : ρ.IntertwiningMap ρ) (B : V ≃ₗ[ℂ] V) (c : ℂ) : Prop :=
  c ≠ 0 ∧ A.toLinearMap = c • B.toLinearMap

/-- Corollary B.3.3(2) in the same direction, with a separate constant
for each source support. -/
def ComponentwiseProportionality (A : ρ.IntertwiningMap ρ) {B : V ≃ₗ[ℂ] V}
    (S : SupportDecomposition ρ B) (c : Bool → ℂ) : Prop :=
  ∀ b, c b ≠ 0 ∧ ∀ x ∈ S.space b, A x = c b • B x

/-- The computed scalars, the sign relation for any scalar labels, and the
reduction to checking either summand for opposite proposed character values. -/
def OppositeActions (P : TwoSummands ρ) (A : ρ.IntertwiningMap ρ)
    (r : Bool → ℂ) (c : ℂ) : Prop :=
  (∀ i, c * r i ≠ 0 ∧ ActsBy (P.part i).toSubmodule A.toLinearMap (c * r i)) ∧
  (∀ ε : Bool → ℂ, (∀ i, ActsBy (P.part i).toSubmodule A.toLinearMap (ε i)) →
    ε true = -ε false) ∧
  ∀ χ : Bool → ℂ, χ true = -χ false → ∀ i,
    ActsBy (P.part i).toSubmodule A.toLinearMap (χ i) →
    ∀ j, ActsBy (P.part j).toSubmodule A.toLinearMap (χ j)

/-- Operator argument of AGIKMS Lemma 6.3.2, including the exceptional
comparison on the two supports and the ensuing one-summand test. -/
def OppositeEigenvaluesStatement : Prop :=
  ∀ {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (P : TwoSummands ρ) (Q : TwoSummands σ)
    (A : ρ.IntertwiningMap ρ) (R : σ.IntertwiningMap σ) (B : V ≃ₗ[ℂ] V)
    (_ : AubertTransport Q P R B) (r : Bool → ℂ) (_ : TemperedRelation Q R r),
    (∀ c, OrdinaryProportionality A B c → OppositeActions P A r c) ∧
    (∀ (S : SupportDecomposition ρ B) (c : Bool → ℂ),
      (∀ i x, x ∈ (P.part i).toSubmodule → A x ∈ (P.part i).toSubmodule) →
      ComponentwiseProportionality A S c →
      c false = c true ∧ OrdinaryProportionality A B (c false) ∧ OppositeActions P A r (c false))

end Langlands.Endoscopy.CoTempered
