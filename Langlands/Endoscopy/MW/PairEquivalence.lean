import Langlands.Endoscopy.MW.DualProduct

/-! # Equivalences of embedded Levi data -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W]

/-- A twisted L-subgroup given in the ambient coordinates. The twist
representative may differ from the ambient one by a dual element. -/
structure LeviEmbedding (L : TwistedMatrixLGroup W) where
  group : Subgroup (ComplexGL L.n × W)
  le : group ≤ L.group
  connected : IsConnected {g | (g, (1 : W)) ∈ group}
  twist : ComplexGL L.n
  mem : twist * L.twist⁻¹ ∈ L.dual
  stable : ∀ x ∈ group, (twist, (1 : W)) * x * (twist, (1 : W))⁻¹ ∈ group
  stable_inv : ∀ x ∈ group, (twist, (1 : W))⁻¹ * x * (twist, (1 : W)) ∈ group

variable {L : TwistedMatrixLGroup W}

abbrev DualSubgroup.embedding (M : DualSubgroup L) : LeviEmbedding L :=
  ⟨M.group, M.le, M.connected, L.twist, by simp, M.stable, M.stable_inv⟩

namespace LeviEmbedding
variable (M : LeviEmbedding L)

abbrev model : TwistedMatrixLGroup W where
  n := L.n
  group := M.group
  connected := M.connected
  twist := M.twist
  twist_conj := M.stable
  twist_conj_inv := M.stable_inv

/-- The embedded twisted Levi L-space. -/
def space : Set (ComplexGL L.n × W) := {x | x * (M.twist, (1 : W))⁻¹ ∈ M.group}

/-- The ambient dual elements stabilizing the twisted Levi L-space. -/
def normalizer : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ (Subgroup.normalizer M.space).comap (MonoidHom.inl (ComplexGL L.n) W)

end LeviEmbedding

variable [TopologicalSpace W]

/-- An embedded twisted subgroup with its endoscopic datum. -/
structure LeviPair (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) where
  levi : LeviEmbedding L
  datum : EndoscopicDatum levi.model a

namespace LeviPair
variable {a : W → ComplexGL L.n} (P Q : LeviPair L a)

/-- The three conjugation conditions of MW I.3.2. -/
def IsEquivalence (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧
  ConjAct.toConjAct x • P.levi.model.dual = Q.levi.model.dual ∧
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • P.datum.group = Q.datum.group ∧
  ∃ z ∈ center Q.levi.model.toMatrixLGroup, x * P.datum.s * x⁻¹ = z * Q.datum.s

def Equivalent : Prop := ∃ x, P.IsEquivalence Q x

/-- The parameter modulo the Levi dual center. -/
def parameterCoset : Set (ComplexGL L.n) :=
  {y | y * P.datum.s⁻¹ ∈ center P.levi.model.toMatrixLGroup}

/-- The simultaneous stabilizer of the dual Levi, the endoscopic subgroup
and the central coset of the parameter. -/
def aut : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ Subgroup.normalizer P.levi.model.dual ⊓
    (Subgroup.normalizer P.datum.group).comap (MonoidHom.inl (ComplexGL L.n) W) ⊓
    Subgroup.normalizer P.parameterCoset

end LeviPair

/-- Pair equivalences transport the embedded twisted Levi and yield the
exact sequence for pair automorphisms and their dual Weyl image. -/
def PairEquivalenceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (a : W → ComplexGL L.n),
    Equivalence (LeviPair.Equivalent (L := L) (a := a)) ∧
    (∀ (P Q : LeviPair L a) (x : ComplexGL L.n), P.IsEquivalence Q x →
      Q.IsEquivalence P x⁻¹ ∧
      (∀ (R : LeviPair L a) y, Q.IsEquivalence R y → P.IsEquivalence R (y * x)) ∧
      ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • P.levi.group = Q.levi.group ∧
      MulAut.conj (x, (1 : W)) '' P.levi.space = Q.levi.space ∧
      (P.datum.IsElliptic ↔ Q.datum.IsElliptic)) ∧
    ∀ P : LeviPair L a,
      (∀ x, x ∈ P.aut ↔ P.IsEquivalence P x) ∧
      P.aut ⊓ P.levi.model.dual = P.datum.aut ∧
      P.levi.model.dual ≤ P.levi.normalizer ∧
      ∃ (h : P.aut ≤ P.levi.normalizer)
        (_ : (P.levi.model.dual.subgroupOf P.levi.normalizer).Normal),
        ((QuotientGroup.mk' (P.levi.model.dual.subgroupOf P.levi.normalizer)).comp
          (Subgroup.inclusion h)).ker = P.datum.aut.subgroupOf P.aut

end Langlands.Endoscopy.MW
