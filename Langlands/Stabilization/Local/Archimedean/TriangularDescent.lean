import Langlands.Stabilization.Local.Archimedean.RationalTheta

/-! # The simultaneous induction on Levi intervals in MW IX.5.14 -/

noncomputable section
open Finset Langlands.Endoscopy.SimultaneousTransfer Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v w t r z

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
  (C : CompactSystem A)

/-- The linear combination of tests obtained by expanding all the proper subtractions. -/
def compactColumn (G : ι) : (A G).Test →ₗ[ℂ] (∀ L, (A L).Test) :=
  rationalTheta C (fun L => LinearMap.single ℂ (fun K => (A K).Test) L) G

/-- Sum a row on a family of tests, all in fixed measure coordinates. -/
def rowValue {W : Type r} [AddCommGroup W] [Module ℂ W]
    (F : ∀ G, (A G).Test →ₗ[ℂ] W) : (∀ L, (A L).Test) →ₗ[ℂ] W :=
  ∑ L, (F L).comp (LinearMap.proj L)

variable {V : ι → Type t} [∀ L, AddCommGroup (V L)] [∀ L, Module ℂ (V L)]
  (ψ : ∀ M G, (A G).Test →ₗ[ℂ] V M)
  (D : ∀ M R, V M →ₗ[ℂ] V R)

/-- Proper constant terms of the rational compact row. The coefficients include
the transverse Levi factors. Only strict ambient decreases can contribute. -/
def ProperThetaDescent
    (d : ι → ι → ι → ι → ℂ)
    (g : ∀ (_ _ G L : ι), (A G).Test →ₗ[ℂ] (A L).Test) : Prop :=
  ∀ M G, M < G → ∀ R, R < M →
    (∀ L, L < G → d R M G L ≠ 0 → ∀ f, (A G).classOf f = 0 →
      (A L).classOf (g R M G L f) = 0) ∧
    ∀ f, D M R (rationalTheta C (ψ M) G f) =
      ∑ L ∈ univ.filter (· < G), d R M G L • rationalTheta C (ψ R) L (g R M G L f)

/-- Algebraic part of IX.5.14. The proper descent law, the leading comparison
and support implications, elliptic cancellation on compact values and cuspidal
separation give simultaneous quotient descent. The last clause applies to any row
annihilating the joint kernel of the ordinary leading maps. -/
def TriangularDescentStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}} (C : CompactSystem A),
  (∀ {W : Type r} [AddCommGroup W] [Module ℂ W] (F : ∀ G, (A G).Test →ₗ[ℂ] W) G f,
    rationalTheta C F G f = rowValue (A := A) F (compactColumn C G f)) ∧
  ∀ {V : ι → Type t} [∀ M, AddCommGroup (V M)] [∀ M, Module ℂ (V M)]
    (ψ φ : ∀ M G, (A G).Test →ₗ[ℂ] V M) (j : ∀ M, (A M).Q →ₗ[ℂ] V M)
    (D : ∀ M R, V M →ₗ[ℂ] V R)
    (d : ι → ι → ι → ι → ℂ)
    (g : ∀ (_ _ G L : ι), (A G).Test →ₗ[ℂ] (A L).Test)
    {Λ : ι → Type z} (B : ∀ M, Λ M → (A M).Q →ₗ[ℂ] ℂ),
    (∀ M G, ¬ M ≤ G → ψ M G = 0) →
    (∀ M f, ψ M M f = j M ((A M).classOf f)) →
    (∀ M x, (∀ L, M < L → rowValue (A := A) (ψ L) x = 0) →
      rowValue (A := A) (φ M) x = rowValue (A := A) (ψ M) x) →
    (∀ M x, (∀ L, M < L → rowValue (A := A) (φ L) x = 0) →
      rowValue (A := A) (φ M) x ∈ LinearMap.range (j M)) →
    ProperThetaDescent C ψ D d g →
    (∀ M G, M < G →
      (∀ L, L < G → ∀ h, C.compactTheta (ψ M) L ((A L).classOf h) =
        rationalTheta C (ψ M) L h) →
      ∀ f q, rationalTheta C (ψ M) G f = j M q → ∀ i, B M i q = 0) →
    (∀ M q, (∀ R, R < M → D M R (j M q) = 0) → (∀ i, B M i q = 0) → j M q = 0) →
    (∀ M G f, (A G).classOf f = 0 →
      rationalTheta C (ψ M) G f = 0 ∧ rationalTheta C (φ M) G f = 0) ∧
    ∀ {W : Type r} [AddCommGroup W] [Module ℂ W] (F : ∀ G, (A G).Test →ₗ[ℂ] W),
      (∀ x, (∀ M, rowValue (A := A) (φ M) x = 0) → rowValue (A := A) F x = 0) →
      ∀ G f, (A G).classOf f = 0 → rationalTheta C F G f = 0

end Langlands.Stabilization.Local.Archimedean
