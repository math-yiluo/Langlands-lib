import Langlands.Endoscopy.Weighted.LogGermRigidity
import Langlands.Endoscopy.Weighted.OrbitalGerm
import Langlands.Stabilization.Ordinary.TestRestrictions

/-! # Recovering the singular value on cuspidal tests -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

set_option autoImplicit false

universe u v w l

namespace Langlands.Stabilization.Ordinary.Local.Germs

/-- A power saving for a constant off the root walls forces it to vanish.
No separation of an arbitrary sum of logarithmic classes is required. -/
def GenericConstant : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S →
    ∀ (d : Torus F I → ℝ), IsRadius d →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 1, d a ≤ C * coordinateRadius a) →
    ∀ c : ℂ, Equivalent S d (fun _ => c) 0 → c = 0

/-- The shifted distribution is tested in an equisingular neighborhood where
the weighted difference is represented by an orbital test. The correction
terms in the deformation expansion belong to the sum of induced spaces. -/
def CuspidalDeformation : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S →
    ∀ (d : Torus F I → ℝ), IsRadius d →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 1, d a ≤ C * coordinateRadius a) →
    ∀ (A : Tests.{v,w}) (L : Type l) (B : L → Tests.{v,w})
      (C : ∀ p, A.Q →ₗ[ℂ] (B p).Q) (f : A.Q),
    f ∈ TestRestrictions.cuspidal C (fun _ => False) →
    ∀ (M : Tests.{v,w}) (H : Torus F I → Filter M.Index)
      (V : Torus F I → Set M.Index) (γ : Torus F I → Dist M)
      (D : Torus F I → ℂ) (ρ : Torus F I → Dist A),
    (∀ᶠ a in 𝓝 1, (∀ α ∈ S, eval α a ≠ 1) →
      Detects M (H a) (V a) ∧ γ a ∈ geometricAt M (H a) ∧
      (∃ φ : M.Q, D a = γ a φ ∧ ∀ᶠ i in H a, i ∈ V a → M.eval i φ = 0) ∧
      ρ a ∈ ⨆ p, LinearMap.range (C p).dualMap) →
    Equivalent S d D (fun a => D 1 + ρ a f) →
    D 1 = 0

end Langlands.Stabilization.Ordinary.Local.Germs

namespace Langlands.Stabilization.Ordinary.Local

/-- The analytic constant lemma and its application to cuspidal deformation. -/
def CuspidalDeformationStatement : Prop :=
  Germs.GenericConstant.{u} ∧ Germs.CuspidalDeformation.{u,v,w,l}

end Langlands.Stabilization.Ordinary.Local
