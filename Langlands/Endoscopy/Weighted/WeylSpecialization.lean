import Langlands.Endoscopy.Weighted.TorusLogNaturality
import Langlands.Endoscopy.Weighted.WeylDescent

/-! # Transport of the torus pairing from a common Weyl action -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology

/-- A common pair of cycles, with a choice of base action on the complex
and a Coxeter group of twists. -/
structure Model (Γ : Type) [Group Γ] where
  H : Type
  [groupH : Group H]
  N : Type
  [groupN : CommGroup N]
  [actionH : MulDistribMulAction H N]
  [actionΓ : MulDistribMulAction Γ N]
  U : Type*
  V : Type*
  A : Type*
  B : Type*
  R : Type*
  S : Type*
  [groupU : CommGroup U]
  [groupV : CommGroup V]
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  [groupR : CommGroup R]
  [groupS : CommGroup S]
  X : TorusComplex H U V
  L : TorusComplex H A B
  Y : TorusComplex H R S
  p : L.Map Y
  h₀ : Function.Surjective p.f₀
  h₁ : Function.Surjective p.f₁
  E : TorusLogCup X p N
  ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ
  j : Γ →* H
  base : ∀ g (a : N), j g • a = g • a
  K : Type*
  [groupK : Group K]
  I : Type*
  matrix : CoxeterMatrix I
  cs : CoxeterSystem matrix K
  ρ : K →* H
  α : Γ →* MulAut K
  trivial : ∀ k (a : N), ρ k • a = a
  simple : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
    j g * ρ (cs.simple b) = ρ (cs.simple c) * j g
  x : (H → U) × V
  z : (H → R) × S
  geometric : X.IsCycle x
  parameter : Y.IsCycle z
  test : ∀ b, ReflectionTest E (ρ (cs.simple b)) x z

attribute [instance] Model.groupH Model.groupN Model.actionH Model.actionΓ Model.groupK
  Model.groupU Model.groupV Model.groupA Model.groupB Model.groupR Model.groupS

namespace Model
variable {Γ : Type} [Group Γ] (M : Model Γ)

def reference : ℂˣ := value M.E M.h₀ M.h₁ M.ι M.j M.base M.x M.z

variable {G U V R S : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup R] [CommGroup S]
  (π : Γ →* G) (C : TorusComplex G U V) (D : TorusComplex Γ R S)

/-- An action obtained by twisting the reference action and maps to and
from the restricted complexes, with adjoint evaluation of periods. -/
structure Specialization where
  i : Γ →* M.H
  twist : Twist M.ρ M.j i M.α
  A : Type*
  B : Type*
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  log : TorusComplex Γ A B
  exp : log.Map (restrict (MonoidHom.id Γ) D)
  h₀ : Function.Surjective exp.f₀
  h₁ : Function.Surjective exp.f₁
  E : TorusLogCup (restrict π C) exp M.N
  geom : (restrict π C).Map (restrict i M.X)
  dual : (restrict i M.Y).Map (restrict (MonoidHom.id Γ) D)
  adj : TorusLogCup.Adjoint E (evaluation M.E i (twist_action M.base twist M.trivial)) geom dual

attribute [instance] Specialization.groupA Specialization.groupB

namespace Specialization
variable {M π C D} (T : M.Specialization π C D)

def pairing : C.Pairing D := TorusLogCup.onCycles π (T.E.pairing T.h₀ T.h₁ M.ι)

/-- Comparison of both representatives up to explicitly given boundaries. -/
structure Represents (y : (G → U) × V) (w : (Γ → R) × S) where
  u : M.U
  v : R
  geom : T.geom.push (pull π y) = pull T.i M.x * (restrict T.i M.X).boundary u
  dual : pull (MonoidHom.id Γ) w =
    T.dual.push (pull T.i M.z) * (restrict (MonoidHom.id Γ) D).boundary v

variable {y : (G → U) × V} {w : (Γ → R) × S}

theorem pair_eq (h : T.Represents y w) (hy : C.IsCycle y) (hw : D.IsCycle w) :
    T.pairing.pair y w = M.reference := by
  let hi := twist_action M.base T.twist M.trivial
  let Q := T.E.pairing T.h₀ T.h₁ M.ι
  let Q' := (evaluation M.E T.i hi).pairing M.h₀ M.h₁ M.ι
  have hn : TorusComplex.Natural T.geom T.dual Q Q' :=
    T.adj.natural T.h₀ T.h₁ M.h₀ M.h₁ M.ι
  have hg := cycle π hy
  have hd := cycle (MonoidHom.id Γ) hw
  have hx := cycle T.i M.geometric
  have hz := cycle T.i M.parameter
  have hg' := T.geom.cycle hg
  rw [h.geom] at hg'
  rw [h.dual] at hd
  change Q.pair (pull π y) (pull (MonoidHom.id Γ) w) = M.reference
  rw [h.dual, Q.change_right _ _ _ hg (T.dual.cycle hz) hd, hn _ _ hg hz, h.geom,
    Q'.change_left _ _ _ hx hz hg']
  exact (descent M.E M.h₀ M.h₁ M.ι M.base T.twist M.trivial M.cs M.simple
    M.geometric M.parameter M.test).symm

end Specialization
end Model
end Langlands.Endoscopy.Weighted.WeylCup
