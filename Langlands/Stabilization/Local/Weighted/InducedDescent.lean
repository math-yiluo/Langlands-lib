import Langlands.Stabilization.Local.Weighted.UniformEstimate
import Langlands.Stabilization.Local.Weighted.GermInduction
import Langlands.Stabilization.Local.TwistedCuspidal

/-! # The two perturbation sums for descent of an induced distribution -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The order is inclusion of split components, with `⊤` the source Levi,
`⊥` the ambient group and `m` the inducing Levi. -/
structure InductionInterval (Y : Λ → SourceSpace F) (m : Λ) (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  D : GermLeviInterval Λ E Unit
  upper : ∀ l, SourceLevi (Y ⊥) (Y l)
  lower : ∀ l, SourceLevi (Y l) (Y ⊤)
  chain : ∀ l p, (upper l).L.chart.j ((lower l).L.chart.j p) = (lower ⊥).L.chart.j p
  c : (Y m).tests.Q →ₗ[ℂ] (Y ⊤).tests.Q
  normalized : NormalizedTerm (lower m) c
  ct : ∀ l, (Y ⊥).tests.Q →ₗ[ℂ] (Y l).tests.Q
  terms : ∀ l, NormalizedTerm (upper l) (ct l)
  identity : ct ⊥ = LinearMap.id
  G : ∀ l, PerturbationSystem.{w} (lower l)
  S : PerturbationSystem.{w} (upper m)
  same : ∀ l p, (G l).d p = (G ⊥).d p
  index : ∀ l p, {k : Λ // l ≤ k} ≃ (G l).indices p
  param : ∀ l p, Torus F ((G ⊥).A p).T → Torus F ((G l).A p).T
  base : ∀ p a, param ⊥ p a = a

namespace InductionInterval

variable {Y : Λ → SourceSpace F} {m : Λ} (D : InductionInterval.{w,v} Y m E)
  (p : rationalPoints (Y ⊤).G)

abbrev Param := Torus F ((D.G ⊥).A p).T

/-- Evaluation of an intermediate row, extended by zero off the incidence relation. -/
def level (l k : Λ) (x : (Y ⊥).tests.Q) (a : D.Param p) : ℂ :=
  if h : l ≤ k then
    let i := D.index l p ⟨k, h⟩
    let B := (D.G l).B p
    (B.ambient i).row (B.translated i (D.param l p a)) (D.ct l x)
  else 0

/-- The coefficient attached to the source and `k` in the ambient chart. -/
def rootCoeff (k : Λ) (a : D.Param p) : ℂ :=
  (D.G ⊥).coeff p a (D.index ⊥ p ⟨k, bot_le⟩)

/-- The correction along the inducing Levi, written by coefficient descent. -/
def outerCoeff (r : Λ) (a : D.Param p) : ℂ :=
  ∑ k, D.D.coeff false r ⊤ m k * D.rootCoeff p k a

/-- The perturbation sum of MW II.1.7(12). -/
def phi (x : (Y ⊥).tests.Q) (a : D.Param p) : ℂ :=
  ∑ r : {r : Λ // r ≤ m}, D.outerCoeff p r.val a * D.level p ⊥ r.val x a

/-- Comparisons among the parameter charts at the source. -/
def Compatible : Prop :=
  ∀ l, Tendsto (D.param l p) ((D.G ⊥).approach p) ((D.G l).approach p) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (D.G ⊥).approach p,
      (D.G l).r p (D.param l p a) ≤ C * (D.G ⊥).r p a) ∧
    ∀ᶠ a in (D.G ⊥).approach p, ∀ k (h : l ≤ k),
      (D.G l).coeff p (D.param l p a) (D.index l p ⟨k, h⟩) = D.rootCoeff p k a

/-- Descent only at the translated points in general position. -/
def GeneralDescent (x : (Y ⊥).tests.Q) : Prop :=
  ∀ᶠ a in (D.G ⊥).approach p, ∀ r k, D.D.coeff false r ⊤ m k ≠ 0 →
    D.level p ⊥ r x a = ∑ l, D.D.coeff false ⊥ k r l * D.level p l k x a

/-- The finite induced orbit expansion, specialization of individual coefficients,
and compatibility of the ordinary tests appearing in local representation. -/
def Specializes : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → rationalPoints (Y m).G) (z : I → ℂ),
    D.c.dualMap ((D.G ⊥).d p).val = ∑ i, z i • (D.S.d (q i)).val ∧
    ∃ (B : Type) (l : Filter B) (_ : l.NeBot) (j : B → D.Param p)
      (t : ∀ i, B → Torus F (D.S.A (q i)).T)
      (e : ∀ i, {r : Λ // r ≤ m} ≃ D.S.indices (q i)),
    Tendsto j l (𝓝 1) ∧ (∀ᶠ b in l, (𝓝[((D.G ⊥).A p).directions] (j b)).NeBot) ∧
    (∀ i, Tendsto (t i) l (D.S.approach (q i))) ∧
    ∀ x : (Y ⊥).tests.Q, ∀ᶠ b in l, ∀ r : {r : Λ // r ≤ m},
      (∀ i, Tendsto (D.outerCoeff p r.val) (𝓝[((D.G ⊥).A p).directions] (j b))
        (𝓝 (D.S.coeff (q i) (t i b) (e i r)))) ∧
      ∃ y : (Y m).tests.Q, (∀ᶠ a in 𝓝[((D.G ⊥).A p).directions] (j b),
          D.level p ⊥ r.val x a = ((D.G ⊥).d p).val (D.c y)) ∧
        ∀ i, ((D.S.B (q i)).ambient (e i r)).row
          ((D.S.B (q i)).translated (e i r) (t i b)) x = (D.S.d (q i)).val y

end InductionInterval
end Langlands.Stabilization.Local.Weighted
