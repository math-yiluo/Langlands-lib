import Langlands.Stabilization.Local.Weighted.UniformEstimateStatement

/-! # Specialization of the perturbation sum for an induced orbit -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w u v

/-- MW II.1.7, specialization through a general point of the larger split torus.
`c` is used by duality. The local tests at each intermediate Levi include the
translation by the general central element. -/
def InducedLimitLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X L M : SourceSpace F}
    {U : SourceLevi X L} (S : PerturbationSystem.{w} U), S.FiniteDescent →
    ∀ (c : L.tests.Q →ₗ[ℂ] M.tests.Q) (δ : sourceGeom M)
      {I : Type} [Fintype I] (q : I → rationalPoints L.G) (z : I → ℂ),
    c.dualMap δ.val = ∑ i, z i • (S.d (q i)).val →
    c.dualMap δ.val ∈ sourceGeom L ∧
    ∀ {T : Type u} [TopologicalSpace T] (A : Set T) (one : T)
      {B : Type v} (l : Filter B) [l.NeBot] (j : B → T),
    Tendsto j l (𝓝 one) → (∀ᶠ b in l, (𝓝[A] (j b)).NeBot) →
    ∀ (t : ∀ i, B → Torus F (S.A (q i)).T),
    (∀ i, Tendsto (t i) l (S.approach (q i))) →
    ∀ {R : Type} [Fintype R] (e : ∀ i, R ≃ S.indices (q i))
      (K J : R → T → ℂ) (f : X.tests.Test),
    let x := X.tests.classOf f
    let Φ := fun a => ∑ r, K r a * J r a
    let Ψ := fun b => ∑ i, z i * (S.B (q i)).approximation (S.Q (q i)) f (t i b)
    (∀ᶠ b in l, ∀ r,
      (∀ i, Tendsto (K r) (𝓝[A] (j b)) (𝓝 (S.coeff (q i) (t i b) (e i r)))) ∧
      ∃ y : L.tests.Q, (∀ᶠ a in 𝓝[A] (j b), J r a = δ.val (c y)) ∧
        ∀ i, ((S.B (q i)).ambient (e i r)).row
          ((S.B (q i)).translated (e i r) (t i b)) x = (S.d (q i)).val y) →
    (∀ᶠ b in l, Tendsto Φ (𝓝[A] (j b)) (𝓝 (Ψ b))) ∧
    Tendsto Ψ l (𝓝 (S.I.integral (c.dualMap δ.val) x)) ∧
    ∀ a, Tendsto Φ (𝓝[A] one) (𝓝 a) → S.I.integral (c.dualMap δ.val) x = a

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InducedLimitLaws
