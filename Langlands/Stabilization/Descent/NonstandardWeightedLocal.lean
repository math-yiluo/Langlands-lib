import Langlands.Stabilization.Descent.NonstandardWeightedGerm
import Langlands.Endoscopy.Weighted.RegularDistributionTransfer

/-! # The local nonstandard weighted comparison in VII.9.2 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.Nonstandard Endoscopy.Weighted CharZeroLocalField
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.Unramified Endoscopy.Weighted.LogGerm

universe u v w t r
universe a x y b z h g o a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7

variable {A B : Tests.{u,v}} {G G' : BasedDatum} {ψ : Isogeny G G'}
  {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}

/-- Compatibility of the regular exponential charts in the chosen orbital
coordinates. The two scalars convert group evaluations to Lie evaluations.
The normalized correspondence has one term on the matching locus. -/
def ExponentialRows (Y : PairedLieEvaluation M π) (m : Matching B A) (U : Set A.Index)
    (s₁ : Form A) (s₂ : Form B) : Prop :=
  ∀ i ∈ U, ∀ hi : i ∈ m.regular,
    ∃ (b : RegularParameter π ρ.first M.first) (k : B.Index) (d e : ℂˣ),
      m.coeff ⟨i, hi⟩ = Finsupp.single k ((e : ℂ) / (d : ℂ)) ∧
      (d : ℂ) * s₁ (A.eval i) = Y.S b ∧ (e : ℂ) * s₂ (B.eval k) = Y.T (Y.j b)

/-- From the regular Lie identity to the weighted group formula at all
geometric distributions in the neighborhood, for any clearing of the
matched simple coroot scales. -/
def NonstandardWeightedLocalStatement : Prop :=
  ∀ (G : BasedDatum.{a,x,y}) (G' : BasedDatum.{b,z,h}) (ψ : Isogeny G G')
    (Γ : Type g) [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    (M : LeviPair ρ) (Ω : Type o) [Fintype Ω]
    (q : SimpleCorootMatching M Ω) (F : Type t) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F],
    5 < residueChar F → ∀ (π : UnramifiedQuotient F Γ)
    (Y : PairedLieEvaluation.{t,g,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,a,x,y,b,z,h} M π),
    PairedRegularIdentity M π Y.j Y.S Y.T →
    ∀ (I : Type) [Fintype I] (S : Finset (I → ℤ)), SmallRootCoordinates S →
    ∀ (A B : Tests.{u,v}) [TopologicalSpace A.Index]
      (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B) (m : Matching B A)
      (T : B.Q →ₗ[ℂ] A.Q), m.IsTransfer T → Dense m.regular →
      (∀ f : A.Q, Continuous fun i => A.eval i f) →
    ∀ (C : Type r) [TopologicalSpace C] (p : A.Index → C) (Z : Set C) (U : Set A.Index)
      (X : Shifts F S A) (X' : Shifts F S B),
      Neighborhood X E H m p Z U → Deformation X X' E H m T p Z →
      ∀ (n : E.Node) (l : H.Node), ExponentialRows Y m U (E.s n) (H.s l) →
        Nonempty (matchedCenter q).Clearing ∧
        ∀ N : (matchedCenter q).Clearing, N.coefficient = ρ.coefficient M ∧
          ∀ δ ∈ geometric A (fun z : Z => classFilter p z.val),
            E.s n δ = (N.coefficient : ℂ) * H.s l (T.dualMap δ)

end Langlands.Stabilization.Descent.Nonstandard.Weighted
