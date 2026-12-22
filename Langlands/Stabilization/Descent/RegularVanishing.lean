import Langlands.Stabilization.Descent.RegularCoefficient
import Langlands.Stabilization.Descent.RecollementSum
import Langlands.Stabilization.Descent.RecollementOrbit

/-! # The regular auxiliary sum for one family of local Levi subgroups -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Topology Coefficient Endoscopy.Data Endoscopy.Parameter

variable {W : Type*} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
  {a : W → ComplexGL B.n} {b : W → ComplexGL C.n}
  {F : EndoscopicDatum C b} {V E : Type*} [Fintype V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The data computing one coefficient of (3) in MW VI.6.10, at a
parameter for which the local Levi family is elliptic. -/
structure RegularContribution (B : TwistedMatrixLGroup W) (a : W → ComplexGL B.n)
    (F : EndoscopicDatum C b) (V E : Type*) [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  D : EndoscopicDatum B a
  s : RegularSpaces V E
  k : CentreDiagram D F V
  T : (V → Submodule ℝ E) → ∀ v, Subgroup (k.place v).H
  dual : (k.M ⧸ k.G.subgroupOf k.M) →* ∀ v, (k.place v).X × (k.place v).Y
  elliptic : D.IsElliptic ↔ s.G' = s.G
  centre : ∀ v, T (fun i => s.R i ⊓ s.L i) v = (k.place v).Z
  comparison : Function.Bijective (descentPair s.G s.A s.M (iSup s.R) (iSup s.L)) →
    Function.Surjective k.vertical ∧ Function.Surjective k.diagonal ∧
      Function.Surjective dual ∧ k.Commutes dual

namespace RegularContribution

variable (r t : RegularContribution B a F V E)

/-- Invertibility of the real descent map. -/
def Regular : Prop := Function.Bijective
  (descentPair r.s.G r.s.A r.s.M (iSup r.s.R) (iSup r.s.L))

/-- Common real spaces and identification of the finite kernels under
translation, supplying invariance of the factors of (6). -/
def Corresponds : Prop :=
  r.s.G = t.s.G ∧ r.s.A = t.s.A ∧ r.s.M = t.s.M ∧ r.s.R = t.s.R ∧ r.s.L = t.s.L ∧
  Nonempty (r.dual.ker ≃ t.dual.ker) ∧
  ∀ v, Nonempty ((r.k.place v).first.ker ≃ (t.k.place v).first.ker) ∧
    Nonempty ((r.k.place v).second.ker ≃ (t.k.place v).second.ker)

/-- A comparison of the dual map with the pair of projections used to
assemble the connected centres. -/
def ProjectsTo (c : ComponentDiagram V) : Prop :=
  ∃ (i : (r.k.M ⧸ r.k.G.subgroupOf r.k.M) → c.X)
    (j : (∀ v, (r.k.place v).X × (r.k.place v).Y) → c.U × (∀ v, c.H v ⧸ c.L v)),
    Function.Surjective j ∧ ∀ x, (c.first.prod c.second) (i x) = j (r.dual x)

/-- Extend the coefficient in (4) by zero for parameters excluded in (3). -/
def weight : Option (RegularContribution B a F V E) → ℂ
  | none => 0
  | some p => (p.s.coefficient p.k p.T : ℂ)

end RegularContribution

namespace CentreAssociation

variable {c : ComponentDiagram V} (d : CentreAssociation c)

/-- The two local character calculations on pp. 741–744, including a
witness to nonrelevance in the corresponding character or norm group. -/
def CharacterFormula (o : RecollementOrbit d.translation.range) : Prop :=
  (∃ χ : (∀ v, d.Q v) →* ℂˣ,
    (∀ p x, o.multiplier (d.translation.rangeRestrict p) x = (χ (d.family p) : ℂ)) ∧
    ∃ q, d.Adjustable q ∧ χ q ≠ 1) ∨
  ((∀ q, d.Adjustable q) ∧ ∃ (E : V → Type) (_ : ∀ v, CommGroup (E v))
    (_ : ∀ v, Finite (E v)) (dual : ∀ v, d.Q v →* (E v →* ℂˣ)) (N : o.X → ∀ v, E v),
    (∀ v, Function.Surjective (dual v)) ∧ (∀ x y, o.stable x y → N x = N y) ∧
    (∀ᶠ x in 𝓝 o.ε, N x = N o.ε) ∧ (∃ v, N o.ε v ≠ 1) ∧
    ∀ p x, o.multiplier (d.translation.rangeRestrict p) x =
      (d.normCharacter dual (N x) (d.family p) : ℂ))

end CentreAssociation

open RegularContribution

universe u v w i j

/-- Vanishing of (3) for a fixed local family from the real and central
comparisons, the transfer of the orbital product, and the local character formulas. -/
def RegularVanishingStatement : Prop :=
  ∀ {W : Type w} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
    {a : W → ComplexGL B.n} {b : W → ComplexGL C.n} {F : EndoscopicDatum C b}
    {V : Type i} [Fintype V] {E : Type j} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c : ComponentDiagram V} (d : CentreAssociation c)
    [Fintype d.translation.range] [Fintype (∀ v, d.Q v)]
    (data : d.B → Option (RegularContribution B a F V E)) (orbital : d.B → V → ℂ),
    let term := fun x => weight (data x) * ∏ v, orbital x v
    barredCentreOrder F ≠ 0 → Function.HasFiniteSupport term →
    (∀ x r, data x = some r → r.Regular → (∏ v, orbital x v) ≠ 0 →
      r.ProjectsTo c ∧ c.cover.range.relIndex c.first.ker ≠ 0 ∧
      (∀ v, (c.L₀ v).relIndex (c.L v) ≠ 0) ∧ Nonempty (∀ v, RootableBy (c.H₀ v) ℕ) ∧
      (∀ z : d.translation.range, ∃ t, data (z.val * x) = some t ∧ r.Corresponds t) ∧
      ∃ (o : RecollementOrbit.{0,u,v} d.translation.range)
        (S : Submodule ℂ (Module.Dual ℂ o.T)) (A : S →ₗ[ℂ] ℂ) (h : ∀ z, o.transport z ∈ S),
        d.CharacterFormula o ∧
        ∀ z : d.translation.range, ∏ v, orbital (z.val * x) v = A ⟨o.transport z, h z⟩) →
    (∀ x, ∑ z : d.translation.range, term (z.val * x) = 0) ∧ (∑ᶠ x, term x) = 0

end Langlands.Stabilization.Descent
